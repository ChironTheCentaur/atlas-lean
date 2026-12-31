/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchKernelCoV3D
public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# The launch kernel at the frozen model is `frozenNormalKernel` (tensor rigidity, K2B-3)

`LaunchKernelCoV3D.launchKernel` is the explicit two-sheet kernel of a launch-form operator with
curves `y = e(s D lv(λ, θ))`. At the frozen model of one box (frame `D = 1` in box units,
`e = frozenExp`: `w ↦ z + w + Q(w₁, w₂) e₀` with `Q = bendForm`, whose Jacobian is `1`) and the
own-bend amplitude of `KernelToBox3D.normalFn` (Gaussian weight `ownBendWeight`, conjugation
`e^{-F Δ₀}`, tensors at launch and at `y`), the launch kernel is exactly
`ScatteringTensorFrozenKernel3D.frozenNormalKernel` off the axis `Δ₁ = Δ₂ = 0`.

The box map of the polar cap chart (plan owner's ruling `t3-scat-4f/l2div/RULING_C2_BOXCOORD.md`,
option (b')) is `Z ↦ c + diag(a t², t, t) Z` in the chart's own coordinates `w`, with `t = x_j`,
`a = 1 / ρ_j` and base point `c₀ = log(1 + x_j / s₀)`. Its kernel pull-back carries the Jacobian
`a t⁴` (`integral_kernel_boxMapA`); `a = 1` is `KernelToBox3D.boxMap`.

## Main results

* `integral_kernel_boxMapA`: `∫ K(Φ Z, y) u(y) dy = ∫ a t⁴ K(Φ Z, Φ Y) u(Φ Y) dY`,
  `Φ = boxMapA a t c`; `boxMapA_one`.
* `frozenPsi_frozenExp`, `det_fderiv_frozenExp` (`= 1`): the frozen exponential map is a shear.
* `frozen_launchKernel_eq`: `launchKernel 1 (frozenExp z) (frozenPsi z) (frozenAmp i j) (z + Δ)
  = frozenNormalKernel i j Δ` whenever `Δ₁² + Δ₂² ≠ 0`.

No mathematical novelty is claimed: the frozen kernel is SUV's model computation.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D

open MeasureTheory Real Set Metric

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply det_diagLin
  integral_comp_diagLin boxMap boxLin boxScale ownBendWeight launchMoment)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (frozenNormalKernel
  kernelTensorVec kernelTensorVec_neg chiMoment)

/-! ## The polar-chart box map `Z ↦ c + diag(a t², t, t) Z` (ruling (b')) -/

/-- The box scales `(a t², t, t)`: normal scale `a t²` (`a = 1 / ρ_j` on the polar cap chart). -/
def boxScaleA (a t : ℝ) : Fin 3 → ℝ := ![a * t ^ 2, t, t]

/-- The inverse box chart `Z ↦ c + diag(a t², t, t) Z`. -/
def boxMapA (a t : ℝ) (c : E3) (Z : E3) : E3 := c + diagLin (boxScaleA a t) Z

theorem boxMapA_apply (a t : ℝ) (c Z : E3) (i : Fin 3) :
    boxMapA a t c Z i = c i + boxScaleA a t i * Z i := by
  simp [boxMapA, diagLin_apply]

/-- `a = 1` is `KernelToBox3D.boxMap`. -/
theorem boxMapA_one (t : ℝ) (c : E3) : boxMapA 1 t c = boxMap t c := by
  funext Z
  simp [boxMapA, boxMap, boxLin, boxScaleA, boxScale]

theorem prod_boxScaleA (a t : ℝ) :
    boxScaleA a t 0 * boxScaleA a t 1 * boxScaleA a t 2 = a * t ^ 4 := by
  simp [boxScaleA]; ring

/-- `∫ f (boxMapA a t c Z) dZ = (a t⁴)⁻¹ ∫ f` for `a > 0`, `t ≠ 0`. -/
theorem integral_boxMapA {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) (c : E3) (f : E3 → ℝ) :
    ∫ Z, f (boxMapA a t c Z) = (a * t ^ 4)⁻¹ * ∫ y, f y := by
  have hpos : 0 < a * t ^ 4 := by positivity
  have h := integral_comp_diagLin (d := boxScaleA a t) (by rw [prod_boxScaleA]; exact hpos.ne')
    (fun w => f (c + w))
  rw [integral_add_left_eq_self (fun y => f y) c, prod_boxScaleA, abs_of_pos hpos] at h
  exact h

/-- **Kernel pull-back to the (b') box.** For `N u z = ∫ K z y · u y dy`, the box kernel is
`a t⁴ K (Φ Z) (Φ Y)` with `Φ = boxMapA a t c`, with no hypothesis on `K` or `u`. -/
theorem integral_kernel_boxMapA {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) (c : E3)
    (K : E3 → E3 → ℝ) (u : E3 → ℝ) (Z : E3) :
    ∫ y, K (boxMapA a t c Z) y * u y =
      ∫ Y, a * t ^ 4 * K (boxMapA a t c Z) (boxMapA a t c Y) * u (boxMapA a t c Y) := by
  have h := integral_boxMapA ha ht c (fun y => K (boxMapA a t c Z) y * u y)
  have h4 : a * t ^ 4 ≠ 0 := by positivity
  simp_rw [mul_assoc, integral_const_mul]
  rw [h]
  field_simp

/-! ## The frozen exponential map: a shear by the bend form -/

/-- The unit normal vector `e₀`. -/
def e0 : E3 := EuclideanSpace.single 0 1

/-- The bend form of the tangential part, `Q(w) = bendForm(w₁, w₂)` (degree 2). -/
def bendQ (a₁ a₂ b : ℝ) (w : E3) : ℝ := bendForm a₁ a₂ b (w 1) (w 2)

/-- The frozen exponential map at `z`: `w ↦ z + w + Q(w) e₀` (the parabola `Δ₀ = λ s + κ s²`). -/
def frozenExp (a₁ a₂ b : ℝ) (z w : E3) : E3 := z + w + bendQ a₁ a₂ b w • e0

/-- Its inverse `y ↦ (y - z) - Q(y - z) e₀`. -/
def frozenPsi (a₁ a₂ b : ℝ) (z y : E3) : E3 := (y - z) - bendQ a₁ a₂ b (y - z) • e0

theorem e0_apply (i : Fin 3) : e0 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [e0]

theorem bendQ_add_smul_e0 (a₁ a₂ b : ℝ) (w : E3) (t : ℝ) :
    bendQ a₁ a₂ b (w + t • e0) = bendQ a₁ a₂ b w := by
  simp [bendQ, e0_apply]

theorem frozenPsi_frozenExp (a₁ a₂ b : ℝ) (z w : E3) :
    frozenPsi a₁ a₂ b z (frozenExp a₁ a₂ b z w) = w := by
  have h : frozenExp a₁ a₂ b z w - z = w + bendQ a₁ a₂ b w • e0 := by
    simp [frozenExp]; abel
  rw [frozenPsi, h, bendQ_add_smul_e0]
  simp

theorem frozenPsi_apply (a₁ a₂ b : ℝ) (z Δ : E3) :
    frozenPsi a₁ a₂ b z (z + Δ) 0 = Δ 0 - bendForm a₁ a₂ b (Δ 1) (Δ 2) ∧
      frozenPsi a₁ a₂ b z (z + Δ) 1 = Δ 1 ∧ frozenPsi a₁ a₂ b z (z + Δ) 2 = Δ 2 := by
  simp [frozenPsi, bendQ, e0_apply]

theorem differentiable_bendQ (a₁ a₂ b : ℝ) : Differentiable ℝ (bendQ a₁ a₂ b) := by
  have h1 : Differentiable ℝ fun w : E3 => w 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiable
  have h2 : Differentiable ℝ fun w : E3 => w 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).differentiable
  unfold bendQ bendForm
  fun_prop

theorem fderiv_bendQ_e0 (a₁ a₂ b : ℝ) (w : E3) : fderiv ℝ (bendQ a₁ a₂ b) w e0 = 0 := by
  have hQ := (differentiable_bendQ a₁ a₂ b w).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => w + t • e0) e0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add w
  have hQ0 : HasFDerivAt (bendQ a₁ a₂ b) (fderiv ℝ (bendQ a₁ a₂ b) w) (w + (0 : ℝ) • e0) := by
    simpa using hQ
  have h1 := hQ0.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => bendQ a₁ a₂ b (w + t • e0)) 0 0 := by
    simp_rw [bendQ_add_smul_e0]; exact hasDerivAt_const _ _
  exact h1.unique h2

theorem hasFDerivAt_frozenExp (a₁ a₂ b : ℝ) (z w : E3) :
    HasFDerivAt (frozenExp a₁ a₂ b z)
      (ContinuousLinearMap.id ℝ E3 + (fderiv ℝ (bendQ a₁ a₂ b) w).smulRight e0) w := by
  have hQ := (differentiable_bendQ a₁ a₂ b w).hasFDerivAt
  have h := ((hasFDerivAt_id w).const_add z).add (hQ.smul_const e0)
  convert h using 1
  funext x
  simp [frozenExp]

/-- **The frozen exponential map has Jacobian `1`.** -/
theorem det_fderiv_frozenExp (a₁ a₂ b : ℝ) (z w : E3) :
    (fderiv ℝ (frozenExp a₁ a₂ b z) w).det = 1 := by
  rw [(hasFDerivAt_frozenExp a₁ a₂ b z w).fderiv]
  set ℓ := fderiv ℝ (bendQ a₁ a₂ b) w with hℓ
  have h0 : ℓ e0 = 0 := fderiv_bendQ_e0 a₁ a₂ b w
  set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix B, Matrix.det_fin_three]
  have hB : ∀ j : Fin 3, B j = EuclideanSpace.single j 1 := fun j => by simp [B]
  have hent : ∀ i j : Fin 3, LinearMap.toMatrix B B
      ((ContinuousLinearMap.id ℝ E3 + ℓ.smulRight e0 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) i j =
      (if i = j then 1 else 0) + ℓ (EuclideanSpace.single j 1) * (if i = 0 then 1 else 0) := by
    intro i j
    rw [LinearMap.toMatrix_apply, hB]
    simp [B, e0_apply, PiLp.single_apply]
  have he0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = e0 := rfl
  simp only [hent, he0, h0]
  norm_num

/-! ## The own-bend frozen amplitude -/

/-- The bend in direction `θ`, `κ(θ) = bendForm(cos θ, sin θ)`. -/
def kθ (a₁ a₂ b θ : ℝ) : ℝ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)

/-- **The frozen own-bend amplitude** at launch `q = (θ, λ, s)`: the Gaussian own-bend weight,
the conjugation `e^{-F Δ₀}` with `Δ₀ = λ s + κ s²`, the launch tensor `p_i(λ, θ)` and the tensor
`p_j(λ + 2 κ s, θ)` of the velocity at `y`. -/
def frozenAmp (F S : ℝ) (χ : ℝ → ℝ) (a₁ a₂ b : ℝ) (i j : Fin 6) (q : ℝ × ℝ × ℝ) : ℝ :=
  ownBendWeight F S χ (kθ a₁ a₂ b q.1) q.2.1 *
    Real.exp (-F * (q.2.1 * q.2.2 + kθ a₁ a₂ b q.1 * q.2.2 ^ 2)) *
    kernelTensorVec q.2.1 (Real.cos q.1) (Real.sin q.1) i *
    kernelTensorVec (q.2.1 + 2 * kθ a₁ a₂ b q.1 * q.2.2) (Real.cos q.1) (Real.sin q.1) j

/-! ## Cosine and sine of the azimuth -/

theorem cylS_pos {v : E3} (h : v 1 ^ 2 + v 2 ^ 2 ≠ 0) : 0 < cylS v :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm h))

theorem norm_cyl (v : E3) : ‖(⟨v 1, v 2⟩ : ℂ)‖ = cylS v := by
  rw [Complex.norm_def, Complex.normSq_mk, cylS]
  congr 1; ring

theorem cos_cylθ {v : E3} (h : v 1 ^ 2 + v 2 ^ 2 ≠ 0) : Real.cos (cylθ v) = v 1 / cylS v := by
  have hne : (⟨v 1, v 2⟩ : ℂ) ≠ 0 := by
    intro h0; apply h; have := congrArg Complex.re h0; have := congrArg Complex.im h0
    simp_all
  rw [cylθ, Complex.cos_arg hne, norm_cyl]

theorem sin_cylθ {v : E3} (h : v 1 ^ 2 + v 2 ^ 2 ≠ 0) : Real.sin (cylθ v) = v 2 / cylS v := by
  have hne : (⟨v 1, v 2⟩ : ℂ) ≠ 0 := by
    intro h0; apply h; have := congrArg Complex.re h0; have := congrArg Complex.im h0
    simp_all
  rw [cylθ, Complex.sin_arg, norm_cyl]

/-- The frozen amplitude at the launch coordinates of `v` only sees `cos`, `sin` of the azimuth. -/
theorem frozenAmp_cylInv (F S : ℝ) (χ : ℝ → ℝ) (a₁ a₂ b : ℝ) (i j : Fin 6) {v : E3}
    (h : v 1 ^ 2 + v 2 ^ 2 ≠ 0) (s : ℝ) :
    frozenAmp F S χ a₁ a₂ b i j ((cylInv v).1, (cylInv v).2.1, s) =
      ownBendWeight F S χ (bendForm a₁ a₂ b (v 1 / cylS v) (v 2 / cylS v)) (cylL v) *
        Real.exp (-F * (cylL v * s + bendForm a₁ a₂ b (v 1 / cylS v) (v 2 / cylS v) * s ^ 2)) *
        kernelTensorVec (cylL v) (v 1 / cylS v) (v 2 / cylS v) i *
        kernelTensorVec (cylL v + 2 * bendForm a₁ a₂ b (v 1 / cylS v) (v 2 / cylS v) * s)
          (v 1 / cylS v) (v 2 / cylS v) j := by
  simp only [frozenAmp, kθ, cylInv, cos_cylθ h, sin_cylθ h]

/-! ## The frozen launch kernel is `frozenNormalKernel` -/

theorem bendForm_neg (a₁ a₂ b w₁ w₂ : ℝ) :
    bendForm a₁ a₂ b (-w₁) (-w₂) = bendForm a₁ a₂ b w₁ w₂ := by
  unfold bendForm; ring

theorem bendForm_smul (a₁ a₂ b r w₁ w₂ : ℝ) :
    bendForm a₁ a₂ b (r * w₁) (r * w₂) = r ^ 2 * bendForm a₁ a₂ b w₁ w₂ := by
  unfold bendForm; ring

theorem ownBendWeight_neg (F S : ℝ) (χ : ℝ → ℝ) (κ μ : ℝ) :
    ownBendWeight F S χ κ (-μ) = ownBendWeight F S χ κ μ := by
  simp [ownBendWeight]

/-- The scalar identity behind the frozen kernel: one sheet's weight, conjugation and `1/r²`,
doubled, is `chiMoment / (κ r²) · e^{-F(u²/(2κ) + κ r²/2)}` with `λ = u - κ r`. -/
theorem frozen_weight_eq (F S : ℝ) (χ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (κ u : ℝ) :
    (r ^ 2)⁻¹ * (2 * (ownBendWeight F S χ κ (u - κ * r) *
      Real.exp (-F * ((u - κ * r) * r + κ * r ^ 2)))) =
      chiMoment F S χ κ / (κ * r ^ 2) *
        Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) := by
  have hm : launchMoment F S χ κ = chiMoment F S χ κ := rfl
  rcases eq_or_ne κ 0 with hκ | hκ
  · simp [hκ, ownBendWeight]
  unfold ownBendWeight
  rw [hm, mul_assoc (chiMoment F S χ κ / (2 * κ)), ← Real.exp_add]
  have he : -F * (u - κ * r) ^ 2 / (2 * κ) + -F * ((u - κ * r) * r + κ * r ^ 2) =
      -F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2) := by
    field_simp; ring
  rw [he]
  field_simp

/-- **K2B-3, frozen model.** At the frozen exponential map (frame `1`, Jacobian `1`) and the
own-bend amplitude, the two-sheet launch kernel is exactly `frozenNormalKernel` off the axis. -/
theorem frozen_launchKernel_eq (F S : ℝ) (χ : ℝ → ℝ) (a₁ a₂ b : ℝ) (i j : Fin 6) (z Δ : E3)
    (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0) :
    launchKernel (fun _ => 1) (frozenExp a₁ a₂ b z) (frozenPsi a₁ a₂ b z)
        (frozenAmp F S χ a₁ a₂ b i j) (z + Δ) =
      frozenNormalKernel F a₁ a₂ b S χ i j Δ := by
  have hD : ∀ v : E3, diagLin (dinv fun _ => (1 : ℝ)) v = v := fun v => by
    ext k; simp [diagLin_apply, dinv]
  set v := frozenPsi a₁ a₂ b z (z + Δ) with hvdef
  obtain ⟨hv0, hv1, hv2⟩ := frozenPsi_apply a₁ a₂ b z Δ
  rw [← hvdef] at hv0 hv1 hv2
  have hvn : (-v) 1 ^ 2 + (-v) 2 ^ 2 ≠ 0 := by simpa [hv1, hv2] using hΔ
  have hvp : v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by simpa [hv1, hv2] using hΔ
  have hS : cylS v = √(Δ 1 ^ 2 + Δ 2 ^ 2) := by simp [cylS, hv1, hv2]
  have hSn : cylS (-v) = √(Δ 1 ^ 2 + Δ 2 ^ 2) := by rw [cylS_neg, hS]
  set r := √(Δ 1 ^ 2 + Δ 2 ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hΔ))
  have hrsq : r ^ 2 = Δ 1 ^ 2 + Δ 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hdens : launchDens (fun _ => 1) (frozenExp a₁ a₂ b z) (frozenPsi a₁ a₂ b z) (z + Δ) =
      (r ^ 2)⁻¹ := by
    simp only [launchDens, hD, det_fderiv_frozenExp, ← hvdef, hS]
    norm_num
  have hc1 : launchCoord (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ) =
      ((cylInv v).1, (cylInv v).2.1, (cylInv v).2.2) := by
    simp only [launchCoord, hD, ← hvdef]
  have hc2 : flipS (launchCoord (fun _ => 1) (fun y => -frozenPsi a₁ a₂ b z y) (z + Δ)) =
      ((cylInv (-v)).1, (cylInv (-v)).2.1, -cylS (-v)) := by
    simp only [launchCoord, hD, ← hvdef, flipS, cylInv]
  unfold launchKernel
  rw [hdens, hc1, hc2, frozenAmp_cylInv F S χ a₁ a₂ b i j hvp,
    frozenAmp_cylInv F S χ a₁ a₂ b i j hvn]
  have hcs : (cylInv v).2.2 = r := hS
  rw [hcs, hS, hSn]
  -- the launch normal velocity `λ = u - κ r`
  set w₁ := Δ 1 / r
  set w₂ := Δ 2 / r
  set κ := bendForm a₁ a₂ b w₁ w₂ with hκ
  set u := Δ 0 / r
  have hQ : bendForm a₁ a₂ b (Δ 1) (Δ 2) = r ^ 2 * κ := by
    rw [hκ, ← bendForm_smul]; congr 1 <;> simp only [w₁, w₂] <;> field_simp
  have hL : cylL v = u - κ * r := by
    rw [cylL, hv0, hS, hQ]; simp only [u]; field_simp
  have hLn : cylL (-v) = -(u - κ * r) := by
    rw [cylL, hSn, ← hL, cylL, hS]; simp [neg_div]
  have hn1 : (-v) 1 / r = -w₁ := by simp [hv1, neg_div, w₁]
  have hn2 : (-v) 2 / r = -w₂ := by simp [hv2, neg_div, w₂]
  rw [hv1, hv2, hL, hLn, hn1, hn2, bendForm_neg, ownBendWeight_neg]
  have ht1 : kernelTensorVec (-(u - κ * r)) (-w₁) (-w₂) i = kernelTensorVec (u - κ * r) w₁ w₂ i :=
    kernelTensorVec_neg _ _ _ i
  have ht2 : kernelTensorVec (-(u - κ * r) + 2 * κ * -r) (-w₁) (-w₂) j =
      kernelTensorVec (u + κ * r) w₁ w₂ j := by
    rw [show -(u - κ * r) + 2 * κ * -r = -(u + κ * r) by ring, kernelTensorVec_neg]
  have ht3 : u - κ * r + 2 * κ * r = u + κ * r := by ring
  rw [ht1, ht2, ht3]
  have hex : -F * (-(u - κ * r) * -r + κ * (-r) ^ 2) = -F * ((u - κ * r) * r + κ * r ^ 2) := by
    ring
  rw [hex]
  have hW := frozen_weight_eq F S χ hr0 κ u
  unfold frozenNormalKernel
  simp only [hΔ, ↓reduceIte]
  rw [← hr, ← hrsq]
  simp only [w₁, w₂, κ, u] at hW ⊢
  rw [← hW]
  ring

end MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D
