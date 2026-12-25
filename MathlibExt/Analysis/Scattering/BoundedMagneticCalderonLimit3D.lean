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
open scoped ENNReal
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

/-! ## Section 3: the per-`s` estimate (pure `L²` bookkeeping) -/

section Estimate

/-- `‖f‖_{L²}` as a real number. -/
def N2 (f : R3 → ℂ) : ℝ := (eLpNorm f 2 volume).toReal

theorem N2_nonneg (f : R3 → ℂ) : 0 ≤ N2 f := ENNReal.toReal_nonneg

/-- **Hölder**: `∫ ‖f‖ ‖g‖ ≤ ‖f‖₂ ‖g‖₂`. -/
theorem integral_norm_mul_le {f g : R3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) volume ∧ ∫ x, ‖f x‖ * ‖g x‖ ≤ N2 f * N2 g := by
  have hi : Integrable (fun x ↦ f x * g x) volume :=
    MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.integrable_mul_of_memLp hf hg
  have e : (fun x ↦ ‖f x‖ * ‖g x‖) = fun x ↦ ‖f x * g x‖ := funext fun x ↦ (norm_mul _ _).symm
  refine ⟨e ▸ hi.norm, ?_⟩
  rw [e, integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable, N2, N2,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
  have h1 : eLpNorm (f * g) 1 volume ≤ eLpNorm f 2 volume * eLpNorm g 2 volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) hf.aestronglyMeasurable hg.aestronglyMeasurable
  refine le_trans (le_of_eq ?_) h1
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
  rfl

/-- A bounded measurable multiplier times a product of two `L²` functions is integrable. -/
theorem integrable_bdd_mul {c f g : R3 → ℂ} {M : ℝ} (hc : AEStronglyMeasurable c volume)
    (hM : ∀ x, ‖c x‖ ≤ M) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x ↦ c x * (f x * g x)) volume := by
  have hi : Integrable (fun x ↦ f x * g x) volume :=
    MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.integrable_mul_of_memLp hf hg
  exact hi.bdd_mul hc (Eventually.of_forall hM)

/-- The pointwise algebra of the `j`-th term. -/
theorem norm_Z_le {e w c d p B1 B2 r1 r2 b1 b2 D1 D2 : ℂ} {a B s : ℝ} (he : ‖e‖ = 1)
    (hw : ‖w‖ ≤ 2 * a) (hc : ‖c‖ ≤ 2 * B) (hd : ‖d‖ ≤ 4 * s) (hp : ‖p‖ ≤ 2 * a ^ 2) :
    ‖Complex.I * e * w * (c * B1 * B2 - d * (r1 * b2 + b1 * r2 + r1 * r2) + D1 * B2 - B1 * D2) +
        p * e * B1 * B2‖ ≤
      2 * a * (2 * B * (‖B1‖ * ‖B2‖) + 4 * s * (‖r1‖ * ‖b2‖ + ‖b1‖ * ‖r2‖ + ‖r1‖ * ‖r2‖) +
        ‖D1‖ * ‖B2‖ + ‖B1‖ * ‖D2‖) + 2 * a ^ 2 * (‖B1‖ * ‖B2‖) := by
  have ha : 0 ≤ 2 * a := (norm_nonneg _).trans hw
  have hS : ‖c * B1 * B2 - d * (r1 * b2 + b1 * r2 + r1 * r2) + D1 * B2 - B1 * D2‖ ≤
      2 * B * (‖B1‖ * ‖B2‖) + 4 * s * (‖r1‖ * ‖b2‖ + ‖b1‖ * ‖r2‖ + ‖r1‖ * ‖r2‖) +
        ‖D1‖ * ‖B2‖ + ‖B1‖ * ‖D2‖ := by
    have t1 : ‖c * B1 * B2‖ ≤ 2 * B * (‖B1‖ * ‖B2‖) := by
      rw [norm_mul, norm_mul, mul_assoc]; gcongr
    have t2 : ‖d * (r1 * b2 + b1 * r2 + r1 * r2)‖ ≤
        4 * s * (‖r1‖ * ‖b2‖ + ‖b1‖ * ‖r2‖ + ‖r1‖ * ‖r2‖) := by
      rw [norm_mul]
      refine mul_le_mul hd ?_ (norm_nonneg _) ((norm_nonneg _).trans hd)
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [norm_mul, norm_mul]
      · rw [norm_mul]
    have t3 : ‖D1 * B2‖ = ‖D1‖ * ‖B2‖ := norm_mul _ _
    have t4 : ‖B1 * D2‖ = ‖B1‖ * ‖D2‖ := norm_mul _ _
    calc _ ≤ ‖c * B1 * B2 - d * (r1 * b2 + b1 * r2 + r1 * r2) + D1 * B2‖ + ‖B1 * D2‖ :=
          norm_sub_le _ _
      _ ≤ ‖c * B1 * B2‖ + ‖d * (r1 * b2 + b1 * r2 + r1 * r2)‖ + ‖D1 * B2‖ + ‖B1 * D2‖ := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by rw [t3, t4]; linarith
  have h1 : ‖Complex.I * e * w * (c * B1 * B2 - d * (r1 * b2 + b1 * r2 + r1 * r2) + D1 * B2 -
      B1 * D2)‖ ≤ 2 * a * (2 * B * (‖B1‖ * ‖B2‖) +
        4 * s * (‖r1‖ * ‖b2‖ + ‖b1‖ * ‖r2‖ + ‖r1‖ * ‖r2‖) + ‖D1‖ * ‖B2‖ + ‖B1‖ * ‖D2‖) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, he, one_mul, one_mul]
    exact mul_le_mul hw hS (norm_nonneg _) ha
  have h2 : ‖p * e * B1 * B2‖ ≤ 2 * a ^ 2 * (‖B1‖ * ‖B2‖) := by
    rw [norm_mul, norm_mul, norm_mul, he, mul_one, mul_assoc]; gcongr
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- The integral of `c₁‖f₁‖‖g₁‖ + c₂‖f₂‖‖g₂‖` is at most `c₁‖f₁‖₂‖g₁‖₂ + c₂‖f₂‖₂‖g₂‖₂`; the
building block for the bound below. -/
theorem integral_pair_le {f g : R3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {c : ℝ}
    (hc : 0 ≤ c) :
    Integrable (fun x ↦ c * (‖f x‖ * ‖g x‖)) volume ∧
      ∫ x, c * (‖f x‖ * ‖g x‖) ≤ c * (N2 f * N2 g) := by
  obtain ⟨hi, hle⟩ := integral_norm_mul_le hf hg
  refine ⟨hi.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hle hc

theorem integral_add_le {f g : R3 → ℝ} {F G : ℝ} (hf : Integrable f volume ∧ ∫ x, f x ≤ F)
    (hg : Integrable g volume ∧ ∫ x, g x ≤ G) :
    Integrable (fun x ↦ f x + g x) volume ∧ ∫ x, f x + g x ≤ F + G := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1]
  exact add_le_add hf.2 hg.2

theorem integral_cmul_le {f : R3 → ℝ} {F c : ℝ} (hc : 0 ≤ c)
    (hf : Integrable f volume ∧ ∫ x, f x ≤ F) :
    Integrable (fun x ↦ c * f x) volume ∧ ∫ x, c * f x ≤ c * F := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.2 hc

/-- **The per-`s` estimate.** Abstract form of the identity after inserting two CGOs
`u₁ = e^{-x·ζ₁}(b₁ + r₁)`, `v = e^{-x·ζ₂}(b₂ + r₂)` with gradients
`e^{-x·ζₖ}(Dₖ - ζₖ(bₖ + rₖ))`, `E = e^{-x·(ζ₁+ζ₂)}`, `|E| = 1`: if the identity holds and
`|ζ₂ - ζ₁ + 2sζ₀| ≤ 2B`, then `2s |∫ (ζ₀·W) b₁ b₂ E|` is bounded by `L²` norms. -/
theorem per_s_estimate {ζ0 ζ₁ ζ₂ : Fin 3 → ℂ} {s a B Q₀ : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q₀)
    {W P D₁ D₂ : Fin 3 → R3 → ℂ} {Qd E b₁ b₂ r₁ r₂ : R3 → ℂ}
    (hE : ∀ x, ‖E x‖ = 1) (hEm : AEStronglyMeasurable E volume)
    (hW : ∀ j x, ‖W j x‖ ≤ 2 * a) (hWm : ∀ j, AEStronglyMeasurable (W j) volume)
    (hP : ∀ j x, ‖P j x‖ ≤ 2 * a ^ 2) (hPm : ∀ j, AEStronglyMeasurable (P j) volume)
    (hQd : ∀ x, ‖Qd x‖ ≤ 2 * Q₀)
    (hζ0 : ∀ j, ‖ζ0 j‖ ≤ 2) (hζ : ∀ j, ‖ζ₂ j - ζ₁ j + 2 * s * ζ0 j‖ ≤ 2 * B)
    (hb₁ : MemLp b₁ 2 volume) (hb₂ : MemLp b₂ 2 volume) (hr₁ : MemLp r₁ 2 volume)
    (hr₂ : MemLp r₂ 2 volume) (hD₁ : ∀ j, MemLp (D₁ j) 2 volume)
    (hD₂ : ∀ j, MemLp (D₂ j) 2 volume)
    (hid : (∑ j, ∫ x, (Complex.I * E x * W j x * ((ζ₂ j - ζ₁ j) * (b₁ x + r₁ x) * (b₂ x + r₂ x) +
        D₁ j x * (b₂ x + r₂ x) - (b₁ x + r₁ x) * D₂ j x) +
        P j x * E x * (b₁ x + r₁ x) * (b₂ x + r₂ x))) +
      ∫ x, Qd x * E x * (b₁ x + r₁ x) * (b₂ x + r₂ x) = 0) :
    2 * s * ‖∫ x, (∑ j, ζ0 j * W j x) * (b₁ x * b₂ x) * E x‖ ≤
      (∑ j, (2 * a * (2 * B * (N2 (b₁ + r₁) * N2 (b₂ + r₂)) +
        4 * s * (N2 r₁ * N2 b₂ + N2 b₁ * N2 r₂ + N2 r₁ * N2 r₂) +
        N2 (D₁ j) * N2 (b₂ + r₂) + N2 (b₁ + r₁) * N2 (D₂ j)) +
        2 * a ^ 2 * (N2 (b₁ + r₁) * N2 (b₂ + r₂)))) +
      2 * Q₀ * (N2 (b₁ + r₁) * N2 (b₂ + r₂)) := by
  set B₁ : R3 → ℂ := b₁ + r₁ with hB₁
  set B₂ : R3 → ℂ := b₂ + r₂ with hB₂
  have hB₁m : MemLp B₁ 2 volume := hb₁.add hr₁
  have hB₂m : MemLp B₂ 2 volume := hb₂.add hr₂
  have eB₁ : ∀ x, b₁ x + r₁ x = B₁ x := fun x ↦ rfl
  have eB₂ : ∀ x, b₂ x + r₂ x = B₂ x := fun x ↦ rfl
  simp only [eB₁, eB₂] at hid
  have ha2 : 0 ≤ 2 * a := by linarith
  have hs4 : 0 ≤ 4 * s := by linarith
  -- the pieces
  set X : Fin 3 → R3 → ℂ := fun j x ↦ Complex.I * E x * W j x * ((ζ₂ j - ζ₁ j) * B₁ x * B₂ x +
    D₁ j x * B₂ x - B₁ x * D₂ j x) + P j x * E x * B₁ x * B₂ x with hX
  set T : Fin 3 → R3 → ℂ := fun j x ↦ ζ0 j * W j x * (b₁ x * b₂ x) * E x with hT
  set Z : Fin 3 → R3 → ℂ := fun j x ↦ X j x + 2 * Complex.I * s * T j x with hZ
  set Y : R3 → ℂ := fun x ↦ Qd x * E x * B₁ x * B₂ x with hY
  have hTi : ∀ j, Integrable (T j) volume := fun j ↦ by
    have := integrable_bdd_mul (c := fun x ↦ ζ0 j * W j x * E x) (M := 2 * (2 * a))
      (((hWm j).const_mul _).mul hEm) (fun x ↦ by
        rw [norm_mul, norm_mul, hE x, mul_one]
        exact mul_le_mul (hζ0 j) (hW j x) (norm_nonneg _) (by norm_num)) hb₁ hb₂
    refine this.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [hT]; ring
  -- pointwise bound
  set Bd : Fin 3 → R3 → ℝ := fun j x ↦ 2 * a * (2 * B * (‖B₁ x‖ * ‖B₂ x‖) +
    4 * s * (‖r₁ x‖ * ‖b₂ x‖ + ‖b₁ x‖ * ‖r₂ x‖ + ‖r₁ x‖ * ‖r₂ x‖) +
    ‖D₁ j x‖ * ‖B₂ x‖ + ‖B₁ x‖ * ‖D₂ j x‖) + 2 * a ^ 2 * (‖B₁ x‖ * ‖B₂ x‖) with hBd
  have hZle : ∀ j x, ‖Z j x‖ ≤ Bd j x := fun j x ↦ by
    have e : Z j x = Complex.I * E x * W j x * ((ζ₂ j - ζ₁ j + 2 * s * ζ0 j) * B₁ x * B₂ x -
        (2 * s * ζ0 j) * (r₁ x * b₂ x + b₁ x * r₂ x + r₁ x * r₂ x) + D₁ j x * B₂ x -
        B₁ x * D₂ j x) + P j x * E x * B₁ x * B₂ x := by
      simp only [hZ, hX, hT, hB₁, hB₂, Pi.add_apply]; ring
    have hd : ‖2 * s * ζ0 j‖ ≤ 4 * s := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs]
      nlinarith [hζ0 j]
    rw [e]
    exact norm_Z_le (hE x) (hW j x) (hζ j) hd (hP j x)
  have hBdi : ∀ j, Integrable (Bd j) volume ∧ ∫ x, Bd j x ≤
      2 * a * (2 * B * (N2 B₁ * N2 B₂) + 4 * s * (N2 r₁ * N2 b₂ + N2 b₁ * N2 r₂ + N2 r₁ * N2 r₂) +
        N2 (D₁ j) * N2 B₂ + N2 B₁ * N2 (D₂ j)) + 2 * a ^ 2 * (N2 B₁ * N2 B₂) := fun j ↦ by
    have p1 := integral_pair_le hB₁m hB₂m (c := 2 * B) (by positivity)
    have p2 := integral_add_le (integral_add_le (integral_norm_mul_le hr₁ hb₂)
      (integral_norm_mul_le hb₁ hr₂)) (integral_norm_mul_le hr₁ hr₂)
    have p5 := integral_norm_mul_le (hD₁ j) hB₂m
    have p6 := integral_norm_mul_le hB₁m (hD₂ j)
    have q := integral_add_le (integral_cmul_le ha2 (integral_add_le (integral_add_le
      (integral_add_le p1 (integral_cmul_le hs4 p2)) p5) p6))
      (integral_pair_le hB₁m hB₂m (c := 2 * a ^ 2) (by positivity))
    exact q
  have hZm : ∀ j, AEStronglyMeasurable (Z j) volume := fun j ↦ by
    have m1 := hB₁m.aestronglyMeasurable
    have m2 := hB₂m.aestronglyMeasurable
    have m3 := (hD₁ j).aestronglyMeasurable
    have m4 := (hD₂ j).aestronglyMeasurable
    have m5 := (hTi j).aestronglyMeasurable
    have mX : AEStronglyMeasurable (X j) volume :=
      ((((aestronglyMeasurable_const.mul hEm).mul (hWm j)).mul
        (((aestronglyMeasurable_const.mul m1).mul m2).add (m3.mul m2) |>.sub (m1.mul m4))).add
        ((((hPm j).mul hEm).mul m1).mul m2))
    exact mX.add (aestronglyMeasurable_const.mul m5)
  have hZi : ∀ j, Integrable (Z j) volume := fun j ↦
    (hBdi j).1.mono' (hZm j) (Eventually.of_forall (hZle j))
  have hXi : ∀ j, Integrable (X j) volume := fun j ↦ by
    have := (hZi j).sub ((hTi j).const_mul (2 * Complex.I * s))
    refine this.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [hZ, Pi.sub_apply]; ring
  have hYle : ∀ x, ‖Y x‖ ≤ 2 * Q₀ * (‖B₁ x‖ * ‖B₂ x‖) := fun x ↦ by
    simp only [hY]
    rw [norm_mul, norm_mul, norm_mul, hE x, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hQd x) (by positivity)
  have hYb := integral_pair_le hB₁m hB₂m (c := 2 * Q₀) (by positivity)
  -- the identity in terms of `Z`
  have hsum : ∫ x, (∑ j, ζ0 j * W j x) * (b₁ x * b₂ x) * E x = ∑ j, ∫ x, T j x := by
    rw [← integral_finsetSum _ fun j _ ↦ hTi j]
    congr 1; funext x; simp only [hT, Finset.sum_mul]
  have hkey : 2 * Complex.I * s * ∫ x, (∑ j, ζ0 j * W j x) * (b₁ x * b₂ x) * E x =
      (∑ j, ∫ x, Z j x) + ∫ x, Y x := by
    have hZs : ∀ j, ∫ x, Z j x = (∫ x, X j x) + 2 * Complex.I * s * ∫ x, T j x := fun j ↦ by
      rw [← integral_const_mul, ← integral_add (hXi j) ((hTi j).const_mul _)]
    rw [hsum, Finset.mul_sum]
    simp only [hZs, Finset.sum_add_distrib]
    have : (∑ j, ∫ x, X j x) + ∫ x, Y x = 0 := hid
    linear_combination -this
  have hnorm : ‖2 * Complex.I * s * ∫ x, (∑ j, ζ0 j * W j x) * (b₁ x * b₂ x) * E x‖ =
      2 * s * ‖∫ x, (∑ j, ζ0 j * W j x) * (b₁ x * b₂ x) * E x‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, mul_one]
  rw [← hnorm, hkey]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)) ?_)
  · exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun x ↦ norm_nonneg _) (hBdi j).1
      (Eventually.of_forall (hZle j))).trans (hBdi j).2)
  · exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun x ↦ norm_nonneg _) hYb.1 (Eventually.of_forall hYle)).trans hYb.2)

end Estimate

/-! ## Section 4: sizes of the CGO amplitude -/

section Amp

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (cutoff contDiff_cutoff hasCompactSupport_cutoff tsupport_cutoff norm_cutoff_le
    pd_eq_zero_of_notMem_tsupport continuous_pd)

/-- **`L²` norm of a bounded function supported in a ball.** -/
theorem N2_le_of_bound {f : R3 → ℂ} {M ρ : ℝ} (hf : AEStronglyMeasurable f volume)
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) (h0 : ∀ x, x ∉ closedBall (0 : R3) ρ → f x = 0) :
    MemLp f 2 volume ∧
      N2 f ≤ M * (volume (closedBall (0 : R3) ρ)).toReal ^ (1 / 2 : ℝ) := by
  set S := closedBall (0 : R3) ρ with hS
  have hSm : MeasurableSet S := measurableSet_closedBall
  have hfin : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hfin
  have hind : S.indicator f = f := by
    funext x; by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h0 x hx]
  have hres : MemLp f 2 (volume.restrict S) :=
    MemLp.of_bound hf.restrict M (Eventually.of_forall hM)
  have hmem : MemLp f 2 volume := by
    rw [← hind]; exact (memLp_indicator_iff_restrict hSm.nullMeasurableSet).2 hres
  refine ⟨hmem, ?_⟩
  have h1 : eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict S) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hSm.nullMeasurableSet, hind]
  have h2 := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict S) (f := f) (C := M)
    hf.restrict (Eventually.of_forall hM)
  rw [N2, h1]
  have hne : (volume.restrict S Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hne h2).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0, Measure.restrict_apply_univ,
    ← ENNReal.toReal_rpow]
  norm_num
  ring

/-- Bounds for the CGO amplitude `χ e^{Φ}` and its derivatives, supported in
`closedBall 0 (R + 2)`. -/
theorem exists_cgoAmp_bounds {R : ℝ} (hR : 0 < R) :
    ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ (Φ : R3 → ℂ), ContDiff ℝ (⊤ : ℕ∞) Φ → ∀ M d : ℝ,
      (∀ x, ‖Φ x‖ ≤ M) → (∀ x j, ‖pd j Φ x‖ ≤ d) →
      (∀ x, ‖cgoAmp hR Φ x‖ ≤ Real.exp M) ∧
      (∀ j x, ‖pd j (cgoAmp hR Φ) x‖ ≤ Real.exp M * (Mχ + d)) ∧
      (∀ x, x ∉ closedBall (0 : R3) (R + 2) → cgoAmp hR Φ x = 0) ∧
      (∀ j x, x ∉ closedBall (0 : R3) (R + 2) → pd j (cgoAmp hR Φ) x = 0) := by
  have h0 : (0 : ℝ) < R + 1 := by linarith
  have h12 : R + 1 < R + 2 := by linarith
  have hχ := contDiff_cutoff h0 h12
  have hb : ∀ j, ∃ C, ∀ x, ‖pd j (cutoff h0 h12) x‖ ≤ C := fun j ↦
    (continuous_pd hχ j).bounded_above_of_compact_support
      ((hasCompactSupport_cutoff h0 h12).fderiv_apply (𝕜 := ℝ) _)
  choose C hC using hb
  refine ⟨max 0 (C 0 + C 1 + C 2), le_max_left _ _, fun Φ hΦ M d hM hd ↦ ?_⟩
  have hCj : ∀ j x, ‖pd j (cutoff h0 h12) x‖ ≤ max 0 (C 0 + C 1 + C 2) := fun j x ↦ by
    have hn : ∀ k, 0 ≤ C k := fun k ↦ (norm_nonneg _).trans (hC k x)
    refine le_max_of_le_right ?_
    fin_cases j <;> simp <;> linarith [hC 0 x, hC 1 x, hC 2 x, hn 0, hn 1, hn 2]
  have hsupp : tsupport (cgoAmp hR Φ) ⊆ closedBall (0 : R3) (R + 2) :=
    (tsupport_mul_subset_left (f := cutoff h0 h12)).trans (tsupport_cutoff h0 h12)
  refine ⟨norm_cgoAmp_le hR hM, fun j x ↦ ?_, fun x hx ↦ ?_, fun j x hx ↦ ?_⟩
  · have e : pd j (cgoAmp hR Φ) x = cutoff h0 h12 x * (Complex.exp (Φ x) * pd j Φ x) +
        pd j (cutoff h0 h12) x * Complex.exp (Φ x) := by
      have := pd_mul hχ (Complex.contDiff_exp.comp hΦ) j x
      have e2 : (Complex.exp ∘ Φ) = fun y ↦ Complex.exp (Φ y) := rfl
      rw [e2, pd_cexp hΦ] at this
      exact this
    rw [e]
    have hE := norm_cexp_le (hM x)
    have hEn : 0 ≤ Real.exp M := (Real.exp_pos _).le
    calc _ ≤ ‖cutoff h0 h12 x * (Complex.exp (Φ x) * pd j Φ x)‖ +
          ‖pd j (cutoff h0 h12) x * Complex.exp (Φ x)‖ := norm_add_le _ _
      _ ≤ 1 * (Real.exp M * d) + max 0 (C 0 + C 1 + C 2) * Real.exp M := by
          rw [norm_mul, norm_mul, norm_mul]
          gcongr
          · exact norm_cutoff_le h0 h12 x
          · exact hd x j
          · exact hCj j x
      _ = _ := by ring
  · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
  · exact pd_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp h)) j

end Amp

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D
