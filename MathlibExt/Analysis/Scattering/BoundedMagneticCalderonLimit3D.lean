/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D
public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: CGOs in the integral identity (rung M4b)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), §3.3: insert two CGO solutions
with `ζ₁ + ζ₂ = -iξ` into the integral identity (their Prop. 3.2, our rung M1), divide by `s` and
let `s → ∞`. This is published mathematics; the file is a formalization.

## Main results

* `zeta1`, `zeta2`, `isCRZeta_zeta1`, `isCRZeta_zeta2`, `zeta1_add_zeta2`, `norm_zeta1_sub_le`,
  `norm_zeta2_sub_le`: the CGO vectors `ζ₁ = sγ₁ + i(-ξ/2 + tγ₂)`, `ζ₂ = -sγ₁ + i(-ξ/2 - tγ₂)`,
  `t = √(s² - |ξ|²/4)`, for `ζ₀ = γ₁ + iγ₂` and `ξ ⊥ γ₁, γ₂`.
* `cgo_hasWeakGradIn`: the explicit weak gradient `e^{-x·ζ}(∇b + ∇r - ζ(b + r))` of a CGO, and
  `cgo_magForm`: the weak equation with that gradient.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D

open MeasureTheory Metric Real Filter Topology
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (magForm magnetic_integral_identity weakGrad_ae_zero_of_ae_zero magForm_congr_ae
    HasWeakGradIn.sub IsGlobalH1 pd_mul)

/-! ## Section 1: the two CGO vectors -/

section Vectors

variable (ζ0 : Fin 3 → ℂ) (ξ : R3)

/-- `|ξ|² = ∑ⱼ ξⱼ²`. -/
def nsq : ℝ := ∑ j, ξ j ^ 2

/-- `t(s) = √(s² - |ξ|²/4)`. -/
def tS (s : ℝ) : ℝ := Real.sqrt (s ^ 2 - nsq ξ / 4)

/-- `ζ₁ = s Re ζ₀ + i(-ξ/2 + t Im ζ₀)`. -/
def zeta1 (s : ℝ) : Fin 3 → ℂ := fun j ↦ ⟨s * (ζ0 j).re, -(ξ j) / 2 + tS ξ s * (ζ0 j).im⟩

/-- `ζ₂ = -s Re ζ₀ + i(-ξ/2 - t Im ζ₀)`. -/
def zeta2 (s : ℝ) : Fin 3 → ℂ := fun j ↦ ⟨-(s * (ζ0 j).re), -(ξ j) / 2 - tS ξ s * (ζ0 j).im⟩

variable {ζ0 ξ}

theorem nsq_nonneg : 0 ≤ nsq ξ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem tS_sq {s : ℝ} (h : nsq ξ / 4 ≤ s ^ 2) : tS ξ s ^ 2 = s ^ 2 - nsq ξ / 4 :=
  Real.sq_sqrt (by linarith)

theorem zeta1_add_zeta2 (s : ℝ) (j : Fin 3) :
    zeta1 ζ0 ξ s j + zeta2 ζ0 ξ s j = -Complex.I * (ξ j : ℂ) := by
  apply Complex.ext <;> simp [zeta1, zeta2]

theorem isCRZeta_zeta1 (hζ : IsCRZeta ζ0 1) (hr : ∑ j, ξ j * (ζ0 j).re = 0)
    (hi : ∑ j, ξ j * (ζ0 j).im = 0) {s : ℝ} (hs : 0 < s) (h : nsq ξ / 4 ≤ s ^ 2) :
    IsCRZeta (zeta1 ζ0 ξ s) s := by
  obtain ⟨-, h1, h2, h3⟩ := hζ
  have ht := tS_sq h
  refine ⟨hs, ?_, ?_, ?_⟩ <;> simp only [zeta1]
  · simp_rw [mul_pow]; rw [← Finset.mul_sum, h1]; ring
  · have : ∀ j, (-(ξ j) / 2 + tS ξ s * (ζ0 j).im) ^ 2 =
        ξ j ^ 2 / 4 - tS ξ s * (ξ j * (ζ0 j).im) + tS ξ s ^ 2 * (ζ0 j).im ^ 2 := fun j ↦ by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.mul_sum, hi, h2, ht, nsq]
    ring
  · have : ∀ j, s * (ζ0 j).re * (-(ξ j) / 2 + tS ξ s * (ζ0 j).im) =
        -(s / 2) * (ξ j * (ζ0 j).re) + s * tS ξ s * ((ζ0 j).re * (ζ0 j).im) := fun j ↦ by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr, h3]
    ring

theorem isCRZeta_zeta2 (hζ : IsCRZeta ζ0 1) (hr : ∑ j, ξ j * (ζ0 j).re = 0)
    (hi : ∑ j, ξ j * (ζ0 j).im = 0) {s : ℝ} (hs : 0 < s) (h : nsq ξ / 4 ≤ s ^ 2) :
    IsCRZeta (zeta2 ζ0 ξ s) s := by
  obtain ⟨-, h1, h2, h3⟩ := hζ
  have ht := tS_sq h
  refine ⟨hs, ?_, ?_, ?_⟩ <;> simp only [zeta2]
  · simp_rw [neg_sq, mul_pow]; rw [← Finset.mul_sum, h1]; ring
  · have : ∀ j, (-(ξ j) / 2 - tS ξ s * (ζ0 j).im) ^ 2 =
        ξ j ^ 2 / 4 + tS ξ s * (ξ j * (ζ0 j).im) + tS ξ s ^ 2 * (ζ0 j).im ^ 2 := fun j ↦ by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.mul_sum, hi, h2, ht, nsq]
    ring
  · have : ∀ j, -(s * (ζ0 j).re) * (-(ξ j) / 2 - tS ξ s * (ζ0 j).im) =
        (s / 2) * (ξ j * (ζ0 j).re) + s * tS ξ s * ((ζ0 j).re * (ζ0 j).im) := fun j ↦ by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr, h3]
    ring

theorem abs_im_le_one (hζ : IsCRZeta ζ0 1) (j : Fin 3) : |(ζ0 j).im| ≤ 1 := by
  have : (ζ0 j).im ^ 2 ≤ 1 := by
    have h := hζ.2.2.1
    rw [one_pow] at h
    exact h ▸ Finset.single_le_sum (f := fun j ↦ (ζ0 j).im ^ 2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_univ j)
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem abs_xi_le (j : Fin 3) : |ξ j| ≤ Real.sqrt (nsq ξ) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ ξ j ^ 2) (fun i _ ↦ sq_nonneg _)
    (Finset.mem_univ j))

/-- `0 ≤ s - t(s) ≤ |ξ|/2` once `s ≥ |ξ|/2`. -/
theorem sub_tS_le {s : ℝ} (hs : Real.sqrt (nsq ξ) / 2 ≤ s) :
    0 ≤ s - tS ξ s ∧ s - tS ξ s ≤ Real.sqrt (nsq ξ) / 2 := by
  set ρ := Real.sqrt (nsq ξ) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = nsq ξ := Real.sq_sqrt nsq_nonneg
  have hs0 : 0 ≤ s := by linarith
  constructor
  · have : tS ξ s ≤ s := by
      rw [tS]; refine Real.sqrt_le_iff.2 ⟨hs0, ?_⟩; nlinarith [nsq_nonneg (ξ := ξ)]
    linarith
  · have : s - ρ / 2 ≤ tS ξ s := by
      rw [tS]; refine Real.le_sqrt_of_sq_le ?_; nlinarith
    linarith

theorem norm_zeta1_sub_le (hζ : IsCRZeta ζ0 1) {s : ℝ} (hs : Real.sqrt (nsq ξ) / 2 ≤ s)
    (j : Fin 3) : ‖zeta1 ζ0 ξ s j - s * ζ0 j‖ ≤ Real.sqrt (nsq ξ) := by
  obtain ⟨h0, h1⟩ := sub_tS_le hs
  have e : zeta1 ζ0 ξ s j - s * ζ0 j = ((-(ξ j) / 2 + (tS ξ s - s) * (ζ0 j).im : ℝ) : ℂ) *
      Complex.I := by
    apply Complex.ext <;> simp [zeta1]
    ring
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hi := abs_im_le_one hζ j
  have hx := abs_xi_le (ξ := ξ) j
  calc |-(ξ j) / 2 + (tS ξ s - s) * (ζ0 j).im| ≤ |ξ j| / 2 + (s - tS ξ s) * 1 := by
        refine (abs_add_le _ _).trans (add_le_add (by rw [abs_div, abs_neg]; norm_num) ?_)
        rw [abs_mul, abs_of_nonpos (by linarith : tS ξ s - s ≤ 0), neg_sub]
        exact mul_le_mul_of_nonneg_left hi h0
    _ ≤ _ := by linarith

theorem norm_zeta2_sub_le (hζ : IsCRZeta ζ0 1) {s : ℝ} (hs : Real.sqrt (nsq ξ) / 2 ≤ s)
    (j : Fin 3) : ‖zeta2 ζ0 ξ s j - s * (-ζ0) j‖ ≤ Real.sqrt (nsq ξ) := by
  obtain ⟨h0, h1⟩ := sub_tS_le hs
  have e : zeta2 ζ0 ξ s j - s * (-ζ0) j = ((-(ξ j) / 2 - (tS ξ s - s) * (ζ0 j).im : ℝ) : ℂ) *
      Complex.I := by
    apply Complex.ext <;> simp [zeta2]
    ring
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hi := abs_im_le_one hζ j
  have hx := abs_xi_le (ξ := ξ) j
  calc |-(ξ j) / 2 - (tS ξ s - s) * (ζ0 j).im| ≤ |ξ j| / 2 + (s - tS ξ s) * 1 := by
        refine (abs_sub _ _).trans (add_le_add (by rw [abs_div, abs_neg]; norm_num) ?_)
        rw [abs_mul, abs_of_nonpos (by linarith : tS ξ s - s ≤ 0), neg_sub]
        exact mul_le_mul_of_nonneg_left hi h0
    _ ≤ _ := by linarith

theorem isCRZeta_neg {ζ : Fin 3 → ℂ} {s : ℝ} (h : IsCRZeta ζ s) : IsCRZeta (-ζ) s := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, ?_, ?_, ?_⟩ <;> simpa using by assumption

/-- `e^{-x·ζ₁} e^{-x·ζ₂} = e^{i x·ξ}`. -/
theorem ez_zeta1_mul_ez_zeta2 (s : ℝ) (x : R3) :
    ez (-zeta1 ζ0 ξ s) x * ez (-zeta2 ζ0 ξ s) x =
      Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) := by
  rw [ez, ez, ← Complex.exp_add, linZ_apply, linZ_apply, ← Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := zeta1_add_zeta2 (ζ0 := ζ0) (ξ := ξ) s j
  simp only [Pi.neg_apply]
  linear_combination (-(x j : ℂ)) * this

end Vectors

/-! ## Section 2: the explicit weak gradient of a CGO -/

section Grad

/-- The restriction of a global `H¹` function to a ball is in `H¹(ball)`. -/
theorem IsGlobalH1.hasWeakGradIn {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (h : IsGlobalH1 f g)
    (R' : ℝ) : HasWeakGradIn R' f g :=
  ⟨h.1.restrict _, fun j ↦ (h.2.1 j).restrict _, fun φ hφ j ↦ h.2.2 φ ⟨hφ.1, hφ.2.1⟩ j⟩

/-- A test function is in `H¹(ℝ³)` with its classical gradient. -/
theorem isGlobalH1_test {b : R3 → ℂ} (hb : IsTest b) : IsGlobalH1 b (fun j ↦ pd j b) := by
  open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D in
  refine ⟨memLp_two_of_test hb.1.continuous hb.2,
    fun j ↦ memLp_two_of_test (continuous_pd hb.1 j) (hasCompactSupport_pd hb.2 j),
    fun φ hφ j ↦ ?_⟩
  exact MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.integral_mul_pd_test
    hb hφ j

theorem IsGlobalH1.add {f₁ f₂ : R3 → ℂ} {g₁ g₂ : Fin 3 → R3 → ℂ} (h₁ : IsGlobalH1 f₁ g₁)
    (h₂ : IsGlobalH1 f₂ g₂) :
    IsGlobalH1 (fun x ↦ f₁ x + f₂ x) (fun j x ↦ g₁ j x + g₂ j x) := by
  refine ⟨h₁.1.add h₂.1, fun j ↦ (h₁.2.1 j).add (h₂.2.1 j), fun φ hφ j ↦ ?_⟩
  open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D in
  have hpc := continuous_pd hφ.1 j
  have hps := hasCompactSupport_pd hφ.2 j
  have i1 := integrable_mul_of_memLp h₁.1 (memLp_two_of_test hpc hps)
  have i2 := integrable_mul_of_memLp h₂.1 (memLp_two_of_test hpc hps)
  have i3 := integrable_mul_of_memLp (h₁.2.1 j) (memLp_two_of_test hφ.1.continuous hφ.2)
  have i4 := integrable_mul_of_memLp (h₂.2.1 j) (memLp_two_of_test hφ.1.continuous hφ.2)
  have e1 : ∫ x, (f₁ x + f₂ x) * pd j φ x = (∫ x, f₁ x * pd j φ x) + ∫ x, f₂ x * pd j φ x := by
    rw [← integral_add i1 i2]; congr 1; funext x; ring
  have e2 : ∫ x, (g₁ j x + g₂ j x) * φ x = (∫ x, g₁ j x * φ x) + ∫ x, g₂ j x * φ x := by
    rw [← integral_add i3 i4]; congr 1; funext x; ring
  rw [e1, e2, h₁.2.2 φ hφ j, h₂.2.2 φ hφ j]; ring

/-- The explicit weak gradient of a CGO: `u = e^{-x·ζ}(b + r)`, `b` a test function, `r ∈ H¹(ℝ³)`
with gradient `Gr`, has weak gradient `e^{-x·ζ}(∂ⱼb + Grⱼ - ζⱼ(b + r))` on every ball. -/
theorem cgo_hasWeakGradIn {ζ : Fin 3 → ℂ} {b r : R3 → ℂ} {Gr : Fin 3 → R3 → ℂ} (hb : IsTest b)
    (hr : IsGlobalH1 r Gr) (R' : ℝ) :
    HasWeakGradIn R' (fun x ↦ ez (-ζ) x * (b x + r x))
      (fun j x ↦ ez (-ζ) x * (pd j b x + Gr j x - ζ j * (b x + r x))) := by
  have h := hasWeakGradIn_ez_mul (-ζ) (IsGlobalH1.hasWeakGradIn (IsGlobalH1.add (isGlobalH1_test hb) hr) R')
  convert h using 3 with j x
  simp only [Pi.neg_apply]; ring

/-- Weak gradients on a ball are unique a.e. on the ball. -/
theorem weakGrad_ae_unique {R' : ℝ} {u : R3 → ℂ} {G G' : Fin 3 → R3 → ℂ}
    (h : HasWeakGradIn R' u G) (h' : HasWeakGradIn R' u G') (j : Fin 3) :
    ∀ᵐ x ∂volume, x ∈ ball (0 : R3) R' → G j x = G' j x := by
  have hs := MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.HasWeakGradIn.sub h h'
  have := weakGrad_ae_zero_of_ae_zero hs isOpen_ball subset_rfl
    (Eventually.of_forall fun x _ ↦ by simp) j
  filter_upwards [this] with x hx hxB
  have := hx hxB
  simp only [Pi.sub_apply] at this
  exact sub_eq_zero.1 this

/-- **A weak solution satisfies the weak equation with any of its weak gradients.** -/
theorem magForm_of_isMagSol {R' : ℝ} {A : Fin 3 → R3 → ℂ} {q u : R3 → ℂ}
    {G : Fin 3 → R3 → ℂ} (hsol : IsMagSol R' A q u) (hG : HasWeakGradIn R' u G) :
    ∀ φ, IsTestIn R' φ → magForm A q u G φ (fun j ↦ pd j φ) = 0 := by
  obtain ⟨G', hG', he⟩ := hsol
  intro φ hφ
  have hS : ∀ᵐ x ∂volume, x ∈ ball (0 : R3) R' → u x = u x ∧ ∀ j, G j x = G' j x := by
    filter_upwards [ae_all_iff.2 fun j ↦ weakGrad_ae_unique hG hG' j] with x hx hxB
    exact ⟨rfl, fun j ↦ hx j hxB⟩
  have hφ0 : ∀ᵐ x ∂volume, x ∉ ball (0 : R3) R' → φ x = 0 :=
    Eventually.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ.2.2 h)
  have hpd0 : ∀ j, ∀ᵐ x ∂volume, x ∉ ball (0 : R3) R' → pd j φ x = 0 := fun j ↦
    Eventually.of_forall fun x hx ↦
      MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.pd_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (hφ.2.2 h)) j
  rw [magForm_congr_ae hS hφ0 hpd0]
  exact he φ hφ

end Grad

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D
