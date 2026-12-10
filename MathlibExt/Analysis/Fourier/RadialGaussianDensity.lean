/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import MathlibExt.Analysis.Fourier.CKMRVInterpReduction

/-!
# Density of radial Gaussians in radial Schwartz space

This module proves that the linear span of the integer-exponent radial Gaussians
`x ↦ exp (-π * (k + 1) * ‖x‖^2)` (`k : ℕ`) is dense in `RadialSchwartz n` for every
dimension `n ≥ 1`, in the strong sense that any continuous linear functional
`L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ` vanishing on all real Gaussians
`gaussianSchwartz n t ht` (indeed, even just on `t = k + 1`, `k : ℕ`) vanishes on every
radial Schwartz function `f : RadialSchwartz n`.

The proof avoids polar coordinates, special functions, and orthogonal expansions altogether:
1. **Fourier-side Gaussian damping:** for `f : RadialSchwartz n`, setting
   `f_ε := 𝓕⁻ ((fun x => exp (-π * ε^2 * ‖x‖^2)) • 𝓕 f)` gives `f_ε → f` in `𝓢(ℝⁿ, ℂ)` as
   `ε → 0`.
2. **Entire radial power series:** for fixed `ε > 0`, expanding `exp (2π i r ξ₀)` under the
   inverse Fourier integral of the radial Gaussian-damped function expresses `f_ε x = F (‖x‖^2)`
   for an entire power series `F s = ∑' m, c m * s^m`.
3. **Smooth radial cutoff:** multiplying by a rescaled 1D smooth bump `b (δ^2 * ‖x‖^2)` converges
   to `f_ε` in `𝓢(ℝⁿ, ℂ)` as `δ → 0` via `SchwartzMap.tendsto_smulLeftCLM_comp_smul`, and
   `H s := b (δ^2 * s) * F s` is smooth on `ℝ` and compactly supported.
4. **`C^Q` Weierstrass approximation in `u(x) = exp (-π ‖x‖^2)`:** setting
   `Ψ y := H (-log y / π) / y` for `y > 0` and `0` for `y ≤ 0` yields a smooth function on `ℝ`
   vanishing near `0` with `u(x) * Ψ(u(x)) = H(‖x‖^2)`. Approximating `iteratedDeriv Q Ψ` on
   `[0, 1]` by a polynomial and integrating `Q` times yields `P : Polynomial ℂ` whose induced
   Gaussian combination `∑ a_k exp (-π (k + 1) ‖x‖^2)` approximates `H ∘ ‖·‖^2` in every
   Schwartz seminorm `(p, q)` with `q ≤ Q`.

Combined with `CKMRVInterpReduction.ckmrv_of_eigen_bases_and_remainder_zero`, this yields
`ckmrv_of_eigen_bases_and_gaussian_reproduction`: to establish `CKMRV n k₀`, it suffices to
construct `+1` and `-1` Fourier eigenfunction interpolation bases and verify the pointwise
reproduction formula on real Gaussians `gaussianSchwartz n t ht`.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

namespace MathlibExt.Analysis.Fourier.RadialGaussianDensity

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVInterpReduction

/-! ### Section 1: Real and complex Schwartz Gaussians -/

section Gaussians

/-- Polynomial-times-exponential global bound: for `c > 0` and `m : ℕ`,
`(1 + u)^m * exp (-c * u^2)` is uniformly bounded on `u ≥ 0`. -/
private lemma one_add_pow_mul_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ m * Real.exp (-c * u ^ 2) ≤ M := by
  refine ⟨2 ^ m * Real.exp c * (m.factorial : ℝ) / c ^ m, by positivity, fun u hu => ?_⟩
  have h1u : 1 + u ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1)]
  have hpow : (1 + u) ^ m ≤ 2 ^ m * (1 + u ^ 2) ^ m := by
    calc (1 + u) ^ m ≤ (2 * (1 + u ^ 2)) ^ m :=
          pow_le_pow_left₀ (by positivity) h1u m
      _ = 2 ^ m * (1 + u ^ 2) ^ m := mul_pow _ _ _
  have hterm : (c * (1 + u ^ 2)) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * (1 + u ^ 2)) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := c * (1 + u ^ 2)) (by positivity) (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    exact (Finset.single_le_sum (fun i _ => by positivity) hmem).trans hsum
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hcpow : (0 : ℝ) < c ^ m := pow_pos hc m
  have hcore : (1 + u ^ 2) ^ m * Real.exp (-c * u ^ 2) ≤
      Real.exp c * (m.factorial : ℝ) / c ^ m := by
    have hmul : (c * (1 + u ^ 2)) ^ m ≤ (m.factorial : ℝ) * Real.exp (c * (1 + u ^ 2)) := by
      linarith [(div_le_iff₀ hfac).mp hterm]
    rw [mul_pow] at hmul
    have h1 : (1 + u ^ 2) ^ m ≤
        (m.factorial : ℝ) * Real.exp (c * (1 + u ^ 2)) / c ^ m := by
      rw [le_div_iff₀ hcpow, mul_comm]
      exact hmul
    calc (1 + u ^ 2) ^ m * Real.exp (-c * u ^ 2)
        ≤ ((m.factorial : ℝ) * Real.exp (c * (1 + u ^ 2)) / c ^ m) * Real.exp (-c * u ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = (Real.exp (c * (1 + u ^ 2)) * Real.exp (-c * u ^ 2)) * (m.factorial : ℝ) / c ^ m := by
          ring
      _ = Real.exp c * (m.factorial : ℝ) / c ^ m := by
          rw [← Real.exp_add]
          have harg : c * (1 + u ^ 2) + -c * u ^ 2 = c := by ring
          rw [harg]
  calc (1 + u) ^ m * Real.exp (-c * u ^ 2)
      ≤ (2 ^ m * (1 + u ^ 2) ^ m) * Real.exp (-c * u ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = 2 ^ m * ((1 + u ^ 2) ^ m * Real.exp (-c * u ^ 2)) := by ring
    _ ≤ 2 ^ m * (Real.exp c * (m.factorial : ℝ) / c ^ m) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = 2 ^ m * Real.exp c * (m.factorial : ℝ) / c ^ m := by ring

/-- The real-valued Gaussian `x ↦ exp (-π * t * ‖x‖^2)` as a Schwartz function on `ℝⁿ`. -/
noncomputable def gaussianSchwartzReal (n : ℕ) (t : ℝ) (ht : 0 < t) :
    𝓢(EuclideanSpace ℝ (Fin n), ℝ) where
  toFun x := Real.exp (-Real.pi * t * ‖x‖ ^ 2)
  smooth' := by
    have hq : Function.HasTemperateGrowth
        (fun x : EuclideanSpace ℝ (Fin n) => -Real.pi * t * ‖x‖ ^ 2) := by
      have h1 := Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin n))
      exact (Function.HasTemperateGrowth.const (-Real.pi * t)).mul h1
    exact Real.contDiff_exp.comp hq.1
  decay' p q := by
    set c : ℝ := Real.pi * t
    have hc : 0 < c := mul_pos Real.pi_pos ht
    let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x => -c * ‖x‖ ^ 2
    have hh : h.HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const (-c)).mul
        (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin n)))
    obtain ⟨k, C, hC, hb⟩ := hh.norm_iteratedFDeriv_le_uniform q
    obtain ⟨M, hM, hMb⟩ := one_add_pow_mul_exp_neg_sq_le hc (p + k * q)
    refine ⟨(q.factorial : ℝ) * (1 + C) ^ q * M, fun x => ?_⟩
    have hexp_d : ∀ i ≤ q, ‖iteratedFDeriv ℝ i Real.exp (h x)‖ ≤ Real.exp (h x) := by
      intro i _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hid : iteratedDeriv i Real.exp (h x) = Real.exp (h x) := by
        simpa using congrArg (fun f : ℝ → ℝ => f (h x)) (iteratedDeriv_exp_const_mul i 1)
      rw [hid, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hD : ∀ i, 1 ≤ i → i ≤ q →
        ‖iteratedFDeriv ℝ i h x‖ ≤ ((1 + C) * (1 + ‖x‖) ^ k) ^ i := by
      intro i hi1 hiq
      have hge1 : 1 ≤ (1 + C) * (1 + ‖x‖) ^ k :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [norm_nonneg x]))
      calc ‖iteratedFDeriv ℝ i h x‖
          ≤ C * (1 + ‖x‖) ^ k := hb i hiq x
        _ ≤ (1 + C) * (1 + ‖x‖) ^ k :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ ((1 + C) * (1 + ‖x‖) ^ k) ^ i := le_self_pow₀ hge1 (Nat.one_le_iff_ne_zero.mp hi1)
    have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp hh.1 (mod_cast le_top) x
      hexp_d hD
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-Real.pi * t * ‖x‖ ^ 2)) =
        Real.exp ∘ h := by
      ext y; simp [h, c, neg_mul]
    rw [hfun]
    have hnormp : ‖x‖ ^ p ≤ (1 + ‖x‖) ^ p :=
      pow_le_pow_left₀ (norm_nonneg x) (by linarith) p
    calc ‖x‖ ^ p * ‖iteratedFDeriv ℝ q (Real.exp ∘ h) x‖
        ≤ (1 + ‖x‖) ^ p * ((q.factorial : ℝ) * Real.exp (h x) *
            ((1 + C) * (1 + ‖x‖) ^ k) ^ q) :=
          mul_le_mul hnormp hcomp (norm_nonneg _) (by positivity)
      _ = (q.factorial : ℝ) * (1 + C) ^ q *
            ((1 + ‖x‖) ^ (p + k * q) * Real.exp (-c * ‖x‖ ^ 2)) := by
          rw [mul_pow, ← pow_mul, pow_add]
          simp only [h]
          ring
      _ ≤ (q.factorial : ℝ) * (1 + C) ^ q * M :=
          mul_le_mul_of_nonneg_left (hMb ‖x‖ (norm_nonneg x)) (by positivity)

@[simp]
theorem gaussianSchwartzReal_apply (n : ℕ) (t : ℝ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianSchwartzReal n t ht x = Real.exp (-Real.pi * t * ‖x‖ ^ 2) :=
  rfl

/-- The complex-valued Gaussian `x ↦ exp (-π * t * ‖x‖^2)` as a Schwartz function on `ℝⁿ`. -/
noncomputable def gaussianSchwartz (n : ℕ) (t : ℝ) (ht : 0 < t) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (gaussianSchwartzReal n t ht)

theorem gaussianSchwartz_apply_ofReal (n : ℕ) (t : ℝ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianSchwartz n t ht x = ↑(Real.exp (-Real.pi * t * ‖x‖ ^ 2)) :=
  rfl

@[simp]
theorem gaussianSchwartz_apply (n : ℕ) (t : ℝ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianSchwartz n t ht x = Complex.exp (-(↑Real.pi * ↑t * (‖x‖ : ℂ) ^ 2)) := by
  rw [gaussianSchwartz_apply_ofReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Every real Gaussian `gaussianSchwartz n t ht` is radial. -/
theorem gaussianSchwartz_radial (n : ℕ) (t : ℝ) (ht : 0 < t) :
    Radial (gaussianSchwartz n t ht) := by
  intro x y hxy
  simp [gaussianSchwartz_apply, hxy]

/-- The Fourier transform of `gaussianSchwartz n t ht` is
`t^(-n/2) • gaussianSchwartz n t⁻¹ _`. -/
theorem fourierCLM_gaussianSchwartz (n : ℕ) (t : ℝ) (ht : 0 < t) :
    FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
        (gaussianSchwartz n t ht) =
      ((t : ℂ) ^ (-(n : ℂ) / 2)) • gaussianSchwartz n t⁻¹ (inv_pos.mpr ht) := by
  ext w
  rw [FourierTransform.fourierCLM_apply, SchwartzMap.fourier_coe, smul_apply, smul_eq_mul]
  have hfun : (gaussianSchwartz n t ht : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun v => Complex.exp (-(↑(Real.pi * t) : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    ext v
    rw [gaussianSchwartz_apply]
    congr 1
    push_cast
    ring
  rw [hfun]
  have hb : 0 < (↑(Real.pi * t) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact mul_pos Real.pi_pos ht
  rw [fourier_gaussian_innerProductSpace hb w]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [hdim, gaussianSchwartz_apply]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hdiv : (Real.pi : ℂ) / ↑(Real.pi * t) = ((t : ℂ))⁻¹ := by
    push_cast
    field_simp
  have hcpow : ((t : ℂ)⁻¹) ^ ((n : ℂ) / 2) = (t : ℂ) ^ (-(n : ℂ) / 2) := by
    have harg : ((t : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg ht.le]
      exact Real.pi_ne_zero.symm
    rw [Complex.inv_cpow_eq_ite]
    simp only [harg, ↓reduceIte, neg_div, Complex.cpow_neg]
  rw [hdiv, hcpow]
  congr 1
  congr 1
  push_cast
  field_simp

/-- Radial derivative of `gaussianSchwartz n t ht` along `realIncl`. -/
theorem deriv_comp_realIncl_gaussianSchwartz (n : ℕ) [NeZero n] (t : ℝ) (ht : 0 < t) (r : ℝ) :
    deriv ((gaussianSchwartz n t ht) ∘ realIncl) r =
      -(2 * (Real.pi : ℂ) * (t : ℂ) * (r : ℂ)) *
        Complex.exp (-(↑Real.pi * ↑t * (r : ℂ) ^ 2)) := by
  have hcomp : ((gaussianSchwartz n t ht) ∘ realIncl) =
      fun s : ℝ => Complex.exp (-(↑Real.pi * ↑t * (s : ℂ) ^ 2)) := by
    ext s
    simp only [Function.comp_apply, gaussianSchwartz_apply, norm_realIncl]
    congr 1
    have hsq : ((|s| : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    rw [hsq]
  rw [hcomp]
  have h1 : HasDerivAt (fun s : ℝ => -(↑Real.pi * ↑t * (s : ℂ) ^ 2))
      (-(2 * (Real.pi : ℂ) * (t : ℂ) * (r : ℂ))) r := by
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    have hsq : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      simpa using hid.fun_pow 2
    have hmul := hsq.const_mul (-(↑Real.pi * ↑t : ℂ))
    convert hmul using 1
    · ext s; ring
    · ring
  have hexp := h1.cexp
  rw [hexp.deriv]
  ring

end Gaussians

/-! ### Section 2: Fourier-side Gaussian damping converges in the Schwartz topology -/

section Damping

variable {n : ℕ}

/-- Multiply a Schwartz function `h` by the rescaled unit Gaussian `x ↦ exp (-π * ε^2 * ‖x‖^2)`. -/
noncomputable def dampenGaussian (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ε : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun x : EuclideanSpace ℝ (Fin n) => gaussianSchwartzReal n 1 one_pos (ε • x)) h

theorem dampenGaussian_apply (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dampenGaussian h ε x =
      Real.exp (-Real.pi * ε ^ 2 * ‖x‖ ^ 2) • h x := by
  have htg : (fun y : EuclideanSpace ℝ (Fin n) =>
      gaussianSchwartzReal n 1 one_pos (ε • y)).HasTemperateGrowth := by
    have h1 := (gaussianSchwartzReal n 1 one_pos).hasTemperateGrowth
    have h2 : (fun y : EuclideanSpace ℝ (Fin n) => ε • y).HasTemperateGrowth := by fun_prop
    exact h1.comp h2
  rw [dampenGaussian, SchwartzMap.smulLeftCLM_apply htg]
  simp only [gaussianSchwartzReal_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have harg : -Real.pi * 1 * (ε ^ 2 * ‖x‖ ^ 2) = -Real.pi * ε ^ 2 * ‖x‖ ^ 2 := by ring
  rw [harg]

/-- Abstract seminorm convergence for rescaling any Schwartz damping factor `g₁` whose values
are `exp (-π * ‖x‖^2)`. Abstracting `g₁` prevents kernel unfolding of `gaussianSchwartzReal`. -/
private lemma tendsto_seminorm_dampen_sub_aux
    (g₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (hg₁ : ∀ x, g₁ x = Real.exp (-Real.pi * ‖x‖ ^ 2))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (p q : ℕ) :
    Tendsto (fun ε : ℝ =>
      (SchwartzMap.smulLeftCLM ℂ (fun x => g₁ (ε • x)) h - h).seminorm ℝ p q) (𝓝 0) (𝓝 0) := by
  let M : ℝ := Real.pi * h.seminorm ℝ (p + 2) q +
    ∑ i ∈ Finset.range (q + 1),
      (q.choose i : ℝ) * g₁.seminorm ℝ 0 i * h.seminorm ℝ p (q - i)
  refine squeeze_zero' (g := fun ε : ℝ => |ε| * M)
    (.of_forall fun _ => apply_nonneg _ _) ?_
    (by simpa only [abs_zero, zero_mul] using (continuous_abs.tendsto 0).mul_const M)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have habs : |ε| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hε
  have htg : (fun y : EuclideanSpace ℝ (Fin n) => g₁ (ε • y)).HasTemperateGrowth :=
    g₁.hasTemperateGrowth.comp (by fun_prop)
  have hsub_fun : ⇑(SchwartzMap.smulLeftCLM ℂ (fun x => g₁ (ε • x)) h - h) =
      fun x => (g₁ (ε • x) - 1) • h x := by
    ext x
    rw [sub_apply, SchwartzMap.smulLeftCLM_apply htg, sub_smul, one_smul]
  refine SchwartzMap.seminorm_le_bound ℝ p q _ (by positivity) fun x => ?_
  rw [hsub_fun]
  have hsmul_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => g₁ (ε • y) - 1) :=
    ((g₁.smooth'.comp (contDiff_id.const_smul ε)).sub contDiff_const)
  have hleib := norm_iteratedFDeriv_smul_le (n := q) hsmul_cd h.smooth' x (mod_cast le_top)
  calc ‖x‖ ^ p * ‖iteratedFDeriv ℝ q (fun y => (g₁ (ε • y) - 1) • h y) x‖
      ≤ ‖x‖ ^ p * ∑ i ∈ Finset.range (q + 1),
          (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => g₁ (ε • y) - 1) x‖ *
            ‖iteratedFDeriv ℝ (q - i) h x‖ :=
        mul_le_mul_of_nonneg_left hleib (by positivity)
    _ = ∑ i ∈ Finset.range (q + 1),
          (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => g₁ (ε • y) - 1) x‖ *
            (‖x‖ ^ p * ‖iteratedFDeriv ℝ (q - i) h x‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ Finset.range (q + 1),
          ((if i = 0 then |ε| * (Real.pi * h.seminorm ℝ (p + 2) q) else 0) +
            |ε| * ((q.choose i : ℝ) * g₁.seminorm ℝ 0 i * h.seminorm ℝ p (q - i))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rcases i with _ | j
        · simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
            norm_iteratedFDeriv_zero]
          have hu : 0 ≤ Real.pi * ε ^ 2 * ‖x‖ ^ 2 := by positivity
          have hexp_le : Real.exp (-(Real.pi * ε ^ 2 * ‖x‖ ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
          have hexp_ge : 1 - Real.pi * ε ^ 2 * ‖x‖ ^ 2 ≤
              Real.exp (-(Real.pi * ε ^ 2 * ‖x‖ ^ 2)) := by
            linarith [Real.add_one_le_exp (-(Real.pi * ε ^ 2 * ‖x‖ ^ 2))]
          have hg0 : ‖g₁ (ε • x) - 1‖ ≤ |ε| * (Real.pi * ‖x‖ ^ 2) := by
            rw [Real.norm_eq_abs]
            have hval : g₁ (ε • x) = Real.exp (-(Real.pi * ε ^ 2 * ‖x‖ ^ 2)) := by
              rw [hg₁ (ε • x)]
              simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
              congr 1; ring
            rw [hval, abs_of_nonpos (sub_nonpos.mpr hexp_le)]
            have hsq : ε ^ 2 ≤ |ε| := by
              rw [← sq_abs, sq]
              exact mul_le_of_le_one_right (abs_nonneg ε) habs
            calc -(Real.exp (-(Real.pi * ε ^ 2 * ‖x‖ ^ 2)) - 1)
                ≤ Real.pi * ε ^ 2 * ‖x‖ ^ 2 := by linarith
              _ = ε ^ 2 * (Real.pi * ‖x‖ ^ 2) := by ring
              _ ≤ |ε| * (Real.pi * ‖x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right hsq (by positivity)
          have hterm0 : ‖g₁ (ε • x) - 1‖ * (‖x‖ ^ p * ‖iteratedFDeriv ℝ q h x‖) ≤
              |ε| * (Real.pi * h.seminorm ℝ (p + 2) q) := by
            calc ‖g₁ (ε • x) - 1‖ * (‖x‖ ^ p * ‖iteratedFDeriv ℝ q h x‖)
                ≤ (|ε| * (Real.pi * ‖x‖ ^ 2)) * (‖x‖ ^ p * ‖iteratedFDeriv ℝ q h x‖) :=
                  mul_le_mul_of_nonneg_right hg0 (by positivity)
              _ = |ε| * (Real.pi * (‖x‖ ^ (p + 2) * ‖iteratedFDeriv ℝ q h x‖)) := by
                  rw [pow_add]; ring
              _ ≤ |ε| * (Real.pi * h.seminorm ℝ (p + 2) q) := by
                  gcongr
                  exact h.le_seminorm ℝ (p + 2) q x
          exact le_add_of_le_of_nonneg hterm0 (by positivity)
        · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
          have hd_sub : iteratedFDeriv ℝ (j + 1) (fun y => g₁ (ε • y) - 1) x =
              iteratedFDeriv ℝ (j + 1) (fun y => g₁ (ε • y)) x := by
            have hcd_sc : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => g₁ (ε • y)) :=
              g₁.smooth'.comp (contDiff_id.const_smul ε)
            rw [fun_iteratedFDeriv_sub_apply
              (hcd_sc.contDiffAt.of_le (mod_cast le_top))
              contDiffAt_const, iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
          have hnorm_d : ‖iteratedFDeriv ℝ (j + 1) (fun y => g₁ (ε • y) - 1) x‖ ≤
              |ε| * g₁.seminorm ℝ 0 (j + 1) := by
            rw [hd_sub, iteratedFDeriv_comp_const_smul (f := (g₁ : _ → ℝ)) _
              (g₁.smooth'.of_le (mod_cast le_top)), norm_smul, norm_pow, Real.norm_eq_abs]
            have hpow : |ε| ^ (j + 1) ≤ |ε| := by
              rw [pow_succ']
              exact mul_le_of_le_one_right (abs_nonneg ε) (pow_le_one₀ (abs_nonneg ε) habs)
            calc |ε| ^ (j + 1) * ‖iteratedFDeriv ℝ (j + 1) g₁ (ε • x)‖
                ≤ |ε| * ‖iteratedFDeriv ℝ (j + 1) g₁ (ε • x)‖ :=
                  mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
              _ ≤ |ε| * g₁.seminorm ℝ 0 (j + 1) :=
                  mul_le_mul_of_nonneg_left
                    (g₁.norm_iteratedFDeriv_le_seminorm ℝ (j + 1) (ε • x)) (abs_nonneg ε)
          calc (q.choose (j + 1) : ℝ) *
                ‖iteratedFDeriv ℝ (j + 1) (fun y => g₁ (ε • y) - 1) x‖ *
                (‖x‖ ^ p * ‖iteratedFDeriv ℝ (q - (j + 1)) h x‖)
              ≤ (q.choose (j + 1) : ℝ) * (|ε| * g₁.seminorm ℝ 0 (j + 1)) *
                  h.seminorm ℝ p (q - (j + 1)) := by
                gcongr
                exact h.le_seminorm ℝ p (q - (j + 1)) x
            _ = |ε| * ((q.choose (j + 1) : ℝ) * g₁.seminorm ℝ 0 (j + 1) *
                  h.seminorm ℝ p (q - (j + 1))) := by ring
    _ = |ε| * M := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (q + 1)) 0]
        simp only [Finset.mem_range, Nat.succ_pos, ↓reduceIte, ← Finset.mul_sum]
        simp only [M]
        ring

/-- As `ε → 0`, `dampenGaussian h ε → h` in every Schwartz seminorm. -/
private lemma tendsto_seminorm_dampenGaussian_sub (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (p q : ℕ) :
    Tendsto (fun ε : ℝ => (dampenGaussian h ε - h).seminorm ℝ p q) (𝓝 0) (𝓝 0) :=
  tendsto_seminorm_dampen_sub_aux (gaussianSchwartzReal n 1 one_pos)
    (fun x => by simp [gaussianSchwartzReal_apply]) h p q

/-- As `ε → 0`, `dampenGaussian h ε → h` in the Schwartz topology. -/
theorem tendsto_dampenGaussian_zero (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun ε : ℝ => dampenGaussian h ε) (𝓝 0) (𝓝 h) := by
  rw [(schwartz_withSeminorms ℝ (EuclideanSpace ℝ (Fin n)) ℂ).tendsto_nhds]
  rintro ⟨p, q⟩ δ hδ
  simpa using (tendsto_seminorm_dampenGaussian_sub h p q).eventually (isOpen_Iio.mem_nhds hδ)

end Damping

/-! ### Section 3: Entire radial profile for Gaussian-damped inverse Fourier transforms -/

section AnalyticProfile

variable {n : ℕ} [NeZero n]

/-- Monomial derivative bound on `[-R, R]` for `R ≥ 1`. -/
private lemma norm_iteratedDeriv_pow_le (m d : ℕ) {R : ℝ} (hR : 1 ≤ R) {s : ℝ} (hs : |s| ≤ R) :
    ‖iteratedDeriv d (fun y : ℝ => (y : ℂ) ^ m) s‖ ≤ (m : ℝ) ^ d * R ^ m := by
  induction d generalizing m with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg s) hs m
  | succ d ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun y : ℝ => (y : ℂ) ^ m) =
        fun y : ℝ => (m : ℂ) * (y : ℂ) ^ (m - 1) := by
      ext y
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      simpa using (hid.fun_pow m).deriv
    rw [hderiv]
    have hcm : iteratedDeriv d (fun y : ℝ => (m : ℂ) * (y : ℂ) ^ (m - 1)) s =
        (m : ℂ) * iteratedDeriv d (fun y : ℝ => (y : ℂ) ^ (m - 1)) s := by simp
    rw [hcm, norm_mul, Complex.norm_natCast]
    rcases m with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel]
      calc ((m' + 1 : ℕ) : ℝ) * ‖iteratedDeriv d (fun y : ℝ => (y : ℂ) ^ m') s‖
          ≤ ((m' + 1 : ℕ) : ℝ) * ((m' : ℝ) ^ d * R ^ m') :=
            mul_le_mul_of_nonneg_left (ih m') (by positivity)
        _ ≤ ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) ^ d * R ^ (m' + 1)) := by
            gcongr
            · exact Nat.cast_le.mpr (Nat.le_succ m')
            · exact Nat.le_succ m'
        _ = ((m' + 1 : ℕ) : ℝ) ^ (d + 1) * R ^ (m' + 1) := by rw [pow_succ']; ring

/-- Elementary inequality `m^d ≤ d! * (exp 1)^m`. -/
private lemma pow_le_factorial_mul_exp_one_pow (m d : ℕ) :
    (m : ℝ) ^ d ≤ (d.factorial : ℝ) * (Real.exp 1) ^ m := by
  have h1 : (m : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (m : ℝ)) (Nat.cast_nonneg m) (d + 1)
    have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    exact (Finset.single_le_sum (fun i _ => by positivity) hmem).trans hsum
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have h2 := (div_le_iff₀ hfac).mp h1
  have hexp_eq : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq] at h2
  linarith

/-- If a radial Schwartz function `g` has Gaussian decay `‖g ξ‖ ≤ C₀ * exp (-π * t * ‖ξ‖^2)`
(`t > 0`), then its inverse Fourier transform `𝓕⁻ g` equals `F (‖x‖^2)` for a power series
`F s = ∑' m, c m * s^m` with infinite radius of convergence, and multiplying `F` by any smooth
compactly supported function `ψ : ℝ → ℝ` yields a smooth function on `ℝ`. -/
private lemma exists_entire_radialProfile_of_gaussian_bound
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hg_rad : Radial g)
    {t C₀ : ℝ} (ht : 0 < t) (hC₀ : 0 ≤ C₀)
    (hdecay : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖g ξ‖ ≤ C₀ * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) :
    ∃ F : ℝ → ℂ,
      (∀ x : EuclideanSpace ℝ (Fin n),
        (FourierTransform.fourierInvCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g) x =
          F (‖x‖ ^ 2)) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ContDiff ℝ ∞ (fun s : ℝ => (ψ s : ℂ) * F s)) := by
  -- Integrability of `exp (A * |ξ 0|) * ‖g ξ‖` for every `A ≥ 0`.
  have hint_exp : ∀ A : ℝ, 0 ≤ A →
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        Real.exp (A * |ξ.ofLp 0|) * ‖g ξ‖) := by
    intro A hA
    have ht2 : 0 < t / 2 := half_pos ht
    have hdom_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (C₀ * Real.exp (A ^ 2 / (2 * Real.pi * t))) *
          gaussianSchwartzReal n (t / 2) ht2 ξ) :=
      (gaussianSchwartzReal n (t / 2) ht2).integrable.const_mul _
    refine hdom_int.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul ((EuclideanSpace.proj (0 : Fin n)).continuous.abs))).mul
        g.continuous.norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), gaussianSchwartzReal_apply]
      have hcoord : |ξ.ofLp 0| ≤ ‖ξ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (0 : Fin n)
      have hsq : A * |ξ.ofLp 0| + (-Real.pi * t * ‖ξ‖ ^ 2) ≤
          A ^ 2 / (2 * Real.pi * t) + (-Real.pi * (t / 2) * ‖ξ‖ ^ 2) := by
        have hpi : 0 < Real.pi * t := mul_pos Real.pi_pos ht
        have hcomp_sq : 0 ≤ (Real.pi * t / 2) * (‖ξ‖ - A / (Real.pi * t)) ^ 2 := by positivity
        have hstep : A * ‖ξ‖ - Real.pi * t * ‖ξ‖ ^ 2 ≤
            A ^ 2 / (2 * Real.pi * t) - Real.pi * (t / 2) * ‖ξ‖ ^ 2 := by
          have hid : (Real.pi * t / 2) * (‖ξ‖ - A / (Real.pi * t)) ^ 2 =
              (A ^ 2 / (2 * Real.pi * t) - Real.pi * (t / 2) * ‖ξ‖ ^ 2) -
                (A * ‖ξ‖ - Real.pi * t * ‖ξ‖ ^ 2) := by
            field_simp [hpi.ne']
            ring
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hcoord hA]
      calc Real.exp (A * |ξ.ofLp 0|) * ‖g ξ‖
          ≤ Real.exp (A * |ξ.ofLp 0|) * (C₀ * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hdecay ξ) (Real.exp_nonneg _)
        _ = C₀ * Real.exp (A * |ξ.ofLp 0| + (-Real.pi * t * ‖ξ‖ ^ 2)) := by
            rw [Real.exp_add]; ring
        _ ≤ C₀ * Real.exp (A ^ 2 / (2 * Real.pi * t) + (-Real.pi * (t / 2) * ‖ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) hC₀
        _ = (C₀ * Real.exp (A ^ 2 / (2 * Real.pi * t))) *
              Real.exp (-Real.pi * (t / 2) * ‖ξ‖ ^ 2) := by
            rw [Real.exp_add]; ring
  -- Integrability of `|ξ 0|^k * ‖g ξ‖` and `(ξ 0)^k * g ξ` for every `k : ℕ`.
  have hint_pow_norm : ∀ k : ℕ,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) => |ξ.ofLp 0| ^ k * ‖g ξ‖) := by
    intro k
    refine ((hint_exp 1 zero_le_one).const_mul (k.factorial : ℝ)).mono' ?_
      (Eventually.of_forall fun ξ => ?_)
    · exact ((((EuclideanSpace.proj (0 : Fin n)).continuous.abs).pow k).mul
        g.continuous.norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hterm : |ξ.ofLp 0| ^ k / (k.factorial : ℝ) ≤ Real.exp |ξ.ofLp 0| := by
        have hsum := Real.sum_le_exp_of_nonneg (x := |ξ.ofLp 0|) (abs_nonneg _) (k + 1)
        exact (Finset.single_le_sum (fun i _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hpow : |ξ.ofLp 0| ^ k ≤ (k.factorial : ℝ) * Real.exp (1 * |ξ.ofLp 0|) := by
        rw [one_mul]
        linarith [(div_le_iff₀ hfac).mp hterm]
      calc |ξ.ofLp 0| ^ k * ‖g ξ‖
          ≤ ((k.factorial : ℝ) * Real.exp (1 * |ξ.ofLp 0|)) * ‖g ξ‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = (k.factorial : ℝ) * (Real.exp (1 * |ξ.ofLp 0|) * ‖g ξ‖) := by ring
  have hint_pow : ∀ k : ℕ,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) => ((ξ.ofLp 0 : ℂ) ^ k) * g ξ) := by
    intro k
    refine (hint_pow_norm k).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (((Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (0 : Fin n)).continuous).pow k).mul
        g.continuous).aestronglyMeasurable
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  -- Define Taylor coefficients `c m`.
  let c : ℕ → ℂ := fun m =>
    ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * m) / ((2 * m).factorial : ℂ)) *
      ∫ ξ : EuclideanSpace ℝ (Fin n), ((ξ.ofLp 0 : ℂ) ^ (2 * m)) * g ξ
  -- Odd moments vanish because `g` is radial (hence even).
  have hodd_zero : ∀ m : ℕ,
      ∫ ξ : EuclideanSpace ℝ (Fin n), ((ξ.ofLp 0 : ℂ) ^ (2 * m + 1)) * g ξ = 0 := by
    intro m
    have hneg : (∫ ξ : EuclideanSpace ℝ (Fin n),
        (((-ξ).ofLp 0 : ℂ) ^ (2 * m + 1)) * g (-ξ)) =
        ∫ ξ : EuclideanSpace ℝ (Fin n), ((ξ.ofLp 0 : ℂ) ^ (2 * m + 1)) * g ξ :=
      integral_neg_eq_self
        (fun ξ : EuclideanSpace ℝ (Fin n) => ((ξ.ofLp 0 : ℂ) ^ (2 * m + 1)) * g ξ) volume
    have hsimp : (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((-ξ).ofLp 0 : ℂ) ^ (2 * m + 1)) * g (-ξ)) =
        fun ξ => -(((ξ.ofLp 0 : ℂ) ^ (2 * m + 1)) * g ξ) := by
      ext ξ
      have hrad : g (-ξ) = g ξ := hg_rad (-ξ) ξ (norm_neg ξ)
      rw [hrad]
      simp [Odd.neg_pow ⟨m, rfl⟩]
    rw [hsimp, integral_neg] at hneg
    have h2 : (2 : ℂ) *
        ∫ ξ : EuclideanSpace ℝ (Fin n), ((ξ.ofLp 0 : ℂ) ^ (2 * m + 1)) * g ξ = 0 := by
      linear_combination -hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- Infinite radius of convergence: `∑' m, ‖c m‖ * R^m < ∞` for all `R > 0`.
  have hsumm_R : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖c m‖ * R ^ m) := by
    intro R hR
    set A : ℝ := 2 * Real.pi * Real.sqrt R
    have hA : 0 ≤ A := by positivity
    refine summable_of_sum_range_le (c := ∫ ξ, Real.exp (A * |ξ.ofLp 0|) * ‖g ξ‖)
      (fun m => by positivity) fun N => ?_
    have hterm_le : ∀ m : ℕ, ‖c m‖ * R ^ m ≤
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          ((A * |ξ.ofLp 0|) ^ (2 * m) / ((2 * m).factorial : ℝ)) * ‖g ξ‖ := by
      intro m
      have hcnorm : ‖c m‖ ≤
          ((2 * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            ∫ ξ : EuclideanSpace ℝ (Fin n), |ξ.ofLp 0| ^ (2 * m) * ‖g ξ‖ := by
        simp only [c, norm_mul, norm_div, norm_pow, Complex.norm_I, mul_one,
          Complex.norm_natCast, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖∫ ξ : EuclideanSpace ℝ (Fin n), ((ξ.ofLp 0 : ℂ) ^ (2 * m)) * g ξ‖
            ≤ ∫ ξ : EuclideanSpace ℝ (Fin n), ‖((ξ.ofLp 0 : ℂ) ^ (2 * m)) * g ξ‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ ξ : EuclideanSpace ℝ (Fin n), |ξ.ofLp 0| ^ (2 * m) * ‖g ξ‖ := by
              congr 1; ext ξ; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc ‖c m‖ * R ^ m
          ≤ (((2 * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
              ∫ ξ : EuclideanSpace ℝ (Fin n), |ξ.ofLp 0| ^ (2 * m) * ‖g ξ‖) * R ^ m :=
            mul_le_mul_of_nonneg_right hcnorm (by positivity)
        _ = (((2 * Real.pi) ^ (2 * m) * R ^ m) / ((2 * m).factorial : ℝ)) *
              ∫ ξ : EuclideanSpace ℝ (Fin n), |ξ.ofLp 0| ^ (2 * m) * ‖g ξ‖ := by ring
        _ = ∫ ξ : EuclideanSpace ℝ (Fin n),
              ((((2 * Real.pi) ^ (2 * m) * R ^ m) / ((2 * m).factorial : ℝ)) *
                (|ξ.ofLp 0| ^ (2 * m) * ‖g ξ‖)) := by
            rw [integral_const_mul]
        _ = ∫ ξ : EuclideanSpace ℝ (Fin n),
              ((A * |ξ.ofLp 0|) ^ (2 * m) / ((2 * m).factorial : ℝ)) * ‖g ξ‖ := by
            congr 1; ext ξ
            have hA2 : A ^ (2 * m) = (2 * Real.pi) ^ (2 * m) * R ^ m := by
              rw [show A ^ (2 * m) = (A ^ 2) ^ m by rw [pow_mul]]
              have hAsq : A ^ 2 = (2 * Real.pi) ^ 2 * R := by
                simp only [A, mul_pow, Real.sq_sqrt hR]
              rw [hAsq, mul_pow, ← pow_mul]
            rw [mul_pow A, hA2]; ring
    calc ∑ m ∈ Finset.range N, ‖c m‖ * R ^ m
        ≤ ∑ m ∈ Finset.range N, ∫ ξ : EuclideanSpace ℝ (Fin n),
            ((A * |ξ.ofLp 0|) ^ (2 * m) / ((2 * m).factorial : ℝ)) * ‖g ξ‖ :=
          Finset.sum_le_sum fun m _ => hterm_le m
      _ = ∫ ξ : EuclideanSpace ℝ (Fin n),
            ∑ m ∈ Finset.range N,
              ((A * |ξ.ofLp 0|) ^ (2 * m) / ((2 * m).factorial : ℝ)) * ‖g ξ‖ := by
          rw [← integral_finsetSum (Finset.range N)]
          intro m _
          have h1 : (fun ξ : EuclideanSpace ℝ (Fin n) =>
              ((A * |ξ.ofLp 0|) ^ (2 * m) / ((2 * m).factorial : ℝ)) * ‖g ξ‖) =
              fun ξ => (A ^ (2 * m) / ((2 * m).factorial : ℝ)) *
                (|ξ.ofLp 0| ^ (2 * m) * ‖g ξ‖) := by
            ext ξ; rw [mul_pow]; ring
          rw [h1]
          exact (hint_pow_norm (2 * m)).const_mul _
      _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin n), Real.exp (A * |ξ.ofLp 0|) * ‖g ξ‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => by positivity)
            (hint_exp A hA) (Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hsub : ∑ m ∈ Finset.range N,
                (A * |ξ.ofLp 0|) ^ (2 * m) / ((2 * m).factorial : ℝ) ≤
              ∑ k ∈ Finset.range (2 * N),
                (A * |ξ.ofLp 0|) ^ k / (k.factorial : ℝ) := by
            let f_term : ℕ → ℝ := fun k => (A * |ξ.ofLp 0|) ^ k / (k.factorial : ℝ)
            have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by
              dsimp only at h; omega
            calc ∑ m ∈ Finset.range N, f_term (2 * m)
                = ∑ k ∈ (Finset.range N).image (fun m => 2 * m), f_term k :=
                  (Finset.sum_image (fun a _ b _ h => hinj h)).symm
              _ ≤ ∑ k ∈ Finset.range (2 * N), f_term k := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
                  intro k hk
                  rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
                  exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
          exact hsub.trans (Real.sum_le_exp_of_nonneg (by positivity) (2 * N))
  -- Define `F s = ∑' m, c m * s^m`.
  refine ⟨fun s : ℝ => ∑' m : ℕ, c m * (s : ℂ) ^ m, ?_, ?_⟩
  · -- Part 1: `(𝓕⁻ g) x = F (‖x‖^2)`.
    intro x
    have hinv_eq_neg : ∀ y : EuclideanSpace ℝ (Fin n),
        (FourierTransform.fourierInvCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g) y =
          (FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g) (-y) := by
      intro y
      change (𝓕⁻ g) y = (𝓕 g) (-y)
      rw [SchwartzMap.fourierInv_apply_eq]
      simp
    have hrad_inv :
        Radial (FourierTransform.fourierInvCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g) := by
      intro y z hyz
      rw [hinv_eq_neg y, hinv_eq_neg z]
      exact hg_rad.fourier (-y) (-z) (by simp [hyz])
    have hx_eq : (FourierTransform.fourierInvCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g) x =
        (FourierTransform.fourierInvCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g) (realIncl ‖x‖) :=
      hrad_inv x (realIncl ‖x‖) (by rw [norm_realIncl, abs_of_nonneg (norm_nonneg x)])
    rw [hx_eq]
    set r : ℝ := ‖x‖
    have hinv_int : (FourierTransform.fourierInvCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g)
        (realIncl r) =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) * g ξ := by
      rw [hinv_eq_neg (realIncl r), FourierTransform.fourierCLM_apply, SchwartzMap.fourier_coe,
        Real.fourier_eq']
      congr 1; ext ξ
      simp only [smul_eq_mul]
      have hinner : @inner ℝ _ _ ξ (-realIncl r) = -(r * ξ.ofLp 0) := by
        rw [inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        congr 1
        rw [Finset.sum_eq_single (0 : Fin n)]
        · simp
        · intro i _ hi
          simp [hi]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hinner]
      congr 2
      push_cast
      ring
    rw [hinv_int]
    -- Use dominated convergence on the even partial sums `∑ k < 2*M` of `exp (2π i r ξ₀)`.
    have hpt_lim : ∀ ξ : EuclideanSpace ℝ (Fin n),
        Tendsto (fun M : ℕ =>
          (∑ k ∈ Finset.range (2 * M),
            (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) ^ k /
              (k.factorial : ℂ)) * g ξ)
          atTop
          (𝓝 (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) * g ξ)) := by
      intro ξ
      set z : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)
      have hexp : Complex.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) z
      have hsum : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
        rw [hexp]
        exact (NormedSpace.expSeries_div_summable z).hasSum
      have hseq : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ))
          atTop (𝓝 (Complex.exp z)) :=
        hsum.tendsto_sum_nat
      have heven : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩)
      exact (hseq.comp heven).mul_const (g ξ)
    have hdom_lim : Tendsto (fun M : ℕ =>
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (∑ k ∈ Finset.range (2 * M),
            (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) ^ k /
              (k.factorial : ℂ)) * g ξ)
        atTop
        (𝓝 (∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) * g ξ)) := by
      refine tendsto_integral_of_dominated_convergence
        (bound := fun ξ => Real.exp (2 * Real.pi * |r| * |ξ.ofLp 0|) * ‖g ξ‖)
        (fun M => ?_) (hint_exp (2 * Real.pi * |r|) (by positivity)) (fun M => ?_)
        (Eventually.of_forall hpt_lim)
      · have hcont_sum : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
            ∑ k ∈ Finset.range (2 * M),
              (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) ^ k /
                (k.factorial : ℂ)) := by
          fun_prop
        exact (hcont_sum.mul g.continuous).aestronglyMeasurable
      · refine Eventually.of_forall fun ξ => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖∑ k ∈ Finset.range (2 * M),
                (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) ^ k /
                  (k.factorial : ℂ)‖
            ≤ ∑ k ∈ Finset.range (2 * M),
                ‖(2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) ^ k /
                  (k.factorial : ℂ)‖ := norm_sum_le _ _
          _ = ∑ k ∈ Finset.range (2 * M),
                (2 * Real.pi * |r| * |ξ.ofLp 0|) ^ k / (k.factorial : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
                Real.norm_eq_abs]
          _ ≤ Real.exp (2 * Real.pi * |r| * |ξ.ofLp 0|) :=
              Real.sum_le_exp_of_nonneg (by positivity) (2 * M)
    have hpartial : ∀ M : ℕ,
        (∫ ξ : EuclideanSpace ℝ (Fin n),
          (∑ k ∈ Finset.range (2 * M),
            (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) ^ k /
              (k.factorial : ℂ)) * g ξ) =
        ∑ m ∈ Finset.range M, c m * ((r ^ 2 : ℝ) : ℂ) ^ m := by
      intro M
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum (Finset.range (2 * M))]
      · have hsplit : ∀ f : ℕ → ℂ, ∑ k ∈ Finset.range (2 * M), f k =
            ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
          intro f
          induction M with
          | zero => simp
          | succ M ih =>
            rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ih]
            ring
        rw [hsplit]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hterm_eq : ∀ k : ℕ,
            (∫ ξ : EuclideanSpace ℝ (Fin n),
              ((2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) ^ k /
                (k.factorial : ℂ)) * g ξ) =
            ((2 * (Real.pi : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) * (r : ℂ) ^ k *
              ∫ ξ : EuclideanSpace ℝ (Fin n), ((ξ.ofLp 0 : ℂ) ^ k) * g ξ := by
          intro k
          have hrew : (fun ξ : EuclideanSpace ℝ (Fin n) =>
              ((2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) ^ k /
                (k.factorial : ℂ)) * g ξ) =
              fun ξ => (((2 * (Real.pi : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) * (r : ℂ) ^ k) *
                (((ξ.ofLp 0 : ℂ) ^ k) * g ξ) := by
            ext ξ; rw [mul_pow, mul_pow]; ring
          rw [hrew, integral_const_mul]
        rw [hterm_eq (2 * m), hterm_eq (2 * m + 1), hodd_zero m, mul_zero, add_zero]
        simp only [c, Complex.ofReal_pow, pow_mul]
        ring
      · intro k _
        have hrew : (fun ξ : EuclideanSpace ℝ (Fin n) =>
            ((2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ξ.ofLp 0 : ℂ)) ^ k /
              (k.factorial : ℂ)) * g ξ) =
            fun ξ => (((2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) ^ k / (k.factorial : ℂ)) *
              (((ξ.ofLp 0 : ℂ) ^ k) * g ξ)) := by
          ext ξ; rw [mul_pow]; ring
        rw [hrew]
        exact (hint_pow k).const_mul _
    have hsum_F : Summable (fun m : ℕ => c m * ((r ^ 2 : ℝ) : ℂ) ^ m) := by
      refine Summable.of_norm_bounded (hsumm_R (r ^ 2) (sq_nonneg r)) fun m => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
    have hlim_F : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, c m * ((r ^ 2 : ℝ) : ℂ) ^ m)
        atTop (𝓝 (∑' m : ℕ, c m * ((r ^ 2 : ℝ) : ℂ) ^ m)) :=
      hsum_F.hasSum.tendsto_sum_nat
    simp_rw [hpartial] at hdom_lim
    exact tendsto_nhds_unique hdom_lim hlim_F
  · -- Part 2: `fun s => (ψ s : ℂ) * F s` is `ContDiff ℝ ∞` for compactly supported smooth `ψ`.
    intro ψ hψ hψc
    have htsum_eq : (fun s : ℝ => (ψ s : ℂ) * ∑' m : ℕ, c m * (s : ℂ) ^ m) =
        fun s : ℝ => ∑' m : ℕ, (ψ s : ℂ) * (c m * (s : ℂ) ^ m) := by
      ext s; rw [tsum_mul_left]
    rw [htsum_eq]
    obtain ⟨R₀, hR₀⟩ := hψc.isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max 1 R₀
    have hR1 : 1 ≤ R := le_max_left 1 R₀
    have hψ_zero : ∀ s : ℝ, R < |s| → ψ s = 0 := by
      intro s hs
      by_contra hne
      have hmem : s ∈ tsupport ψ := subset_tsupport ψ hne
      have hle : |s| ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem
      linarith [le_max_right (1 : ℝ) R₀]
    have hψ_cd : ContDiff ℝ ∞ (fun s : ℝ => (ψ s : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hψ
    have hψ_bd : ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧
        ∀ i ≤ k, ∀ s : ℝ, ‖iteratedFDeriv ℝ i (fun y : ℝ => (ψ y : ℂ)) s‖ ≤ A := by
      intro k
      obtain ⟨A, hA0, hA⟩ := hψc.exists_bound_iteratedFDeriv hψ k
      refine ⟨A, hA0, fun i hi s => ?_⟩
      change ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ ψ) s‖ ≤ A
      rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hψ.contDiffAt (mod_cast le_top)]
      exact hA i hi s
    choose A hA0 hA using hψ_bd
    let v : ℕ → ℕ → ℝ := fun k m =>
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A k * ((k - i).factorial : ℝ)) *
        (‖c m‖ * (Real.exp 1 * R) ^ m)
    refine contDiff_tsum (N := (⊤ : ℕ∞)) (v := v)
      (fun m => hψ_cd.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow m)))
      (fun k _ => (hsumm_R (Real.exp 1 * R) (by positivity)).mul_left _)
      (fun k m s _ => ?_)
    by_cases hs : R < |s|
    · have hzero_ev : (fun y : ℝ => (ψ y : ℂ) * (c m * (y : ℂ) ^ m)) =ᶠ[𝓝 s] 0 := by
        have hopen : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hs] with y hy
        simp [hψ_zero y hy]
      have hzero_d : iteratedFDeriv ℝ k (fun y : ℝ => (ψ y : ℂ) * (c m * (y : ℂ) ^ m)) s = 0 := by
        rw [(hzero_ev.iteratedFDeriv ℝ k).eq_of_nhds]
        cases k with
        | zero => ext; simp
        | succ k' => simp
      rw [hzero_d, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hA0 k)) (Nat.cast_nonneg _)) (by positivity)
    · have hsle : |s| ≤ R := not_lt.mp hs
      have hterm_cd : ContDiff ℝ ∞ (fun y : ℝ => c m * (y : ℂ) ^ m) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.pow m)
      have hleib := norm_iteratedFDeriv_mul_le (n := k) hψ_cd hterm_cd s (mod_cast le_top)
      refine hleib.trans ?_
      simp only [v, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow_d : ‖iteratedFDeriv ℝ (k - i) (fun y : ℝ => c m * (y : ℂ) ^ m) s‖ ≤
          ‖c m‖ * (((k - i).factorial : ℝ) * (Real.exp 1 * R) ^ m) := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hcm : iteratedDeriv (k - i) (fun y : ℝ => c m * (y : ℂ) ^ m) s =
            c m * iteratedDeriv (k - i) (fun y : ℝ => (y : ℂ) ^ m) s := by simp
        rw [hcm, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖iteratedDeriv (k - i) (fun y : ℝ => (y : ℂ) ^ m) s‖
            ≤ (m : ℝ) ^ (k - i) * R ^ m := norm_iteratedDeriv_pow_le m (k - i) hR1 hsle
          _ ≤ ((k - i).factorial : ℝ) * (Real.exp 1) ^ m * R ^ m :=
              mul_le_mul_of_nonneg_right (pow_le_factorial_mul_exp_one_pow m (k - i))
                (by positivity)
          _ = ((k - i).factorial : ℝ) * (Real.exp 1 * R) ^ m := by rw [mul_pow]; ring
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : ℝ => (ψ y : ℂ)) s‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun y : ℝ => c m * (y : ℂ) ^ m) s‖
          ≤ (k.choose i : ℝ) * A k *
              (‖c m‖ * (((k - i).factorial : ℝ) * (Real.exp 1 * R) ^ m)) := by
            have hA_nn : 0 ≤ (k.choose i : ℝ) * A k :=
              mul_nonneg (Nat.cast_nonneg _) (hA0 k)
            gcongr
            exact hA k i hik s
        _ = (k.choose i : ℝ) * A k * ((k - i).factorial : ℝ) *
              (‖c m‖ * (Real.exp 1 * R) ^ m) := by ring

end AnalyticProfile

/-! ### Section 4: `C^Q` polynomial approximation on `[0, 1]` and Gaussian seminorm control -/

section PolynomialApprox

/-- Evaluating a complex polynomial along `ℝ → ℂ` is smooth. -/
private lemma contDiff_poly_eval (P : Polynomial ℂ) :
    ContDiff ℝ ∞ (fun s : ℝ => P.eval (s : ℂ)) := by
  have hfun : (fun s : ℝ => P.eval (s : ℂ)) =
      fun s : ℝ => ∑ k ∈ P.support, P.coeff k * (s : ℂ) ^ k := by
    ext s
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun]
  exact ContDiff.sum fun k _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)

/-- Formal antiderivative of a complex polynomial with constant term `0`:
`polyAntideriv (∑ a_k X^k) = ∑ (a_k / (k + 1)) X^(k + 1)`. -/
private noncomputable def polyAntideriv (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k / ((k + 1 : ℕ) : ℂ)) * Polynomial.X ^ (k + 1)

private lemma polyAntideriv_eval (P : Polynomial ℂ) (z : ℂ) :
    (polyAntideriv P).eval z =
      ∑ k ∈ P.support, (P.coeff k / ((k + 1 : ℕ) : ℂ)) * z ^ (k + 1) := by
  unfold polyAntideriv
  change Polynomial.evalRingHom z _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

private lemma polyAntideriv_eval_zero (P : Polynomial ℂ) :
    (polyAntideriv P).eval 0 = 0 := by
  rw [polyAntideriv_eval]
  simp

private lemma deriv_polyAntideriv_eval (P : Polynomial ℂ) (t : ℝ) :
    deriv (fun s : ℝ => (polyAntideriv P).eval (s : ℂ)) t = P.eval (t : ℂ) := by
  have hfun : (fun s : ℝ => (polyAntideriv P).eval (s : ℂ)) =
      fun s : ℝ => ∑ k ∈ P.support,
        (P.coeff k / ((k + 1 : ℕ) : ℂ)) * (s : ℂ) ^ (k + 1) := by
    ext s
    exact polyAntideriv_eval P (s : ℂ)
  rw [hfun]
  have hhd : HasDerivAt (fun s : ℝ => ∑ k ∈ P.support,
      (P.coeff k / ((k + 1 : ℕ) : ℂ)) * (s : ℂ) ^ (k + 1))
      (∑ k ∈ P.support, P.coeff k * (t : ℂ) ^ k) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hpow := (hid.fun_pow (k + 1)).const_mul (P.coeff k / ((k + 1 : ℕ) : ℂ))
    convert hpow using 1
    simp only [Nat.add_sub_cancel, mul_one]
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hne]
  rw [hhd.deriv, Polynomial.eval_eq_sum, Polynomial.sum_def]

/-- Any smooth function `Ψ : ℝ → ℂ` vanishing to all orders at `0` can be approximated in
`C^Q([0, 1])` by a complex polynomial. -/
private lemma exists_poly_approx_iteratedDeriv (Q : ℕ) :
    ∀ (Ψ : ℝ → ℂ), ContDiff ℝ ∞ Ψ → (∀ j < Q, iteratedDeriv j Ψ 0 = 0) →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ P : Polynomial ℂ, ∀ j ≤ Q, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDeriv j (fun s : ℝ => Ψ s - P.eval (s : ℂ)) y‖ ≤ ε := by
  induction Q with
  | zero =>
    intro Ψ hΨ _ ε hε
    have hcont_re : ContinuousOn (fun s : ℝ => (Ψ s).re) (Set.Icc 0 1) :=
      (Complex.continuous_re.comp hΨ.continuous).continuousOn
    have hcont_im : ContinuousOn (fun s : ℝ => (Ψ s).im) (Set.Icc 0 1) :=
      (Complex.continuous_im.comp hΨ.continuous).continuousOn
    obtain ⟨pRe, hpRe⟩ :=
      exists_polynomial_near_of_continuousOn 0 1 _ hcont_re (ε / 2) (half_pos hε)
    obtain ⟨pIm, hpIm⟩ :=
      exists_polynomial_near_of_continuousOn 0 1 _ hcont_im (ε / 2) (half_pos hε)
    refine ⟨pRe.map Complex.ofRealHom +
        Polynomial.C Complex.I * pIm.map Complex.ofRealHom, fun j hj y hy => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    have heval_map : ∀ p : Polynomial ℝ,
        (p.map Complex.ofRealHom).eval (y : ℂ) = ((p.eval y : ℝ) : ℂ) := by
      intro p
      have h := Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := p) (x := y)
      simpa using h
    simp only [iteratedDeriv_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      heval_map]
    have hdecomp : Ψ y - (((pRe.eval y : ℝ) : ℂ) + Complex.I * ((pIm.eval y : ℝ) : ℂ)) =
        (((Ψ y).re - pRe.eval y : ℝ) : ℂ) +
          Complex.I * (((Ψ y).im - pIm.eval y : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hdecomp]
    calc ‖(((Ψ y).re - pRe.eval y : ℝ) : ℂ) +
            Complex.I * (((Ψ y).im - pIm.eval y : ℝ) : ℂ)‖
        ≤ ‖(((Ψ y).re - pRe.eval y : ℝ) : ℂ)‖ +
            ‖Complex.I * (((Ψ y).im - pIm.eval y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |pRe.eval y - (Ψ y).re| + |pIm.eval y - (Ψ y).im| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_sub_comm (Ψ y).im]
      _ ≤ ε / 2 + ε / 2 := add_le_add (hpRe y hy).le (hpIm y hy).le
      _ = ε := add_halves ε
  | succ Q ih =>
    intro Ψ hΨ hzero ε hε
    have hΨ'_cd : ContDiff ℝ ∞ (deriv Ψ) := by
      rw [contDiff_infty]
      intro m
      have h1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) Ψ := hΨ.of_le (mod_cast le_top)
      exact (contDiff_succ_iff_deriv.mp h1).2.2
    have hΨ'_zero : ∀ j < Q, iteratedDeriv j (deriv Ψ) 0 = 0 := by
      intro j hj
      rw [← iteratedDeriv_succ']
      exact hzero (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨P', hP'⟩ := ih (deriv Ψ) hΨ'_cd hΨ'_zero hε
    let P : Polynomial ℂ := polyAntideriv P'
    have hP_cd : ContDiff ℝ ∞ (fun s : ℝ => P.eval (s : ℂ)) := contDiff_poly_eval P
    have hderiv_diff : deriv (fun s : ℝ => Ψ s - P.eval (s : ℂ)) =
        fun s : ℝ => deriv Ψ s - P'.eval (s : ℂ) := by
      ext s
      rw [deriv_fun_sub (hΨ.differentiable (by simp) s) (hP_cd.differentiable (by simp) s),
        deriv_polyAntideriv_eval]
    refine ⟨P, fun j hj y hy => ?_⟩
    rcases j with _ | j'
    · simp only [iteratedDeriv_zero]
      have h0 : Ψ 0 - P.eval (0 : ℂ) = 0 := by
        have hΨ0 : Ψ 0 = 0 := by simpa [iteratedDeriv_zero] using hzero 0 (Nat.succ_pos Q)
        rw [hΨ0, polyAntideriv_eval_zero, sub_zero]
      have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (f := fun s : ℝ => Ψ s - P.eval (s : ℂ))
        (C := ε)
        (fun s _ => (hΨ.sub hP_cd).differentiable (by simp) s)
        (fun s hs => by
          rw [hderiv_diff]
          simpa [iteratedDeriv_zero] using hP' 0 (Nat.zero_le Q) s hs)
        (Set.left_mem_Icc.mpr zero_le_one) hy
      rw [Complex.ofReal_zero, h0, sub_zero, sub_zero, Real.norm_of_nonneg hy.1] at hmv
      exact hmv.trans (mul_le_of_le_one_right hε.le hy.2)
    · rw [iteratedDeriv_succ', hderiv_diff]
      exact hP' j' (Nat.le_of_succ_le_succ hj) y hy

/-- Universal Schwartz seminorm bound for `x ↦ exp (-π ‖x‖^2) * E (exp (-π ‖x‖^2))`
in terms of the `C^q([0, 1])` norm of `E`. -/
private lemma seminorm_gaussian_mul_comp_le (n p q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : ℝ → ℂ), ContDiff ℝ ∞ E →
      ∀ (ε : ℝ), 0 ≤ ε →
      (∀ j ≤ q, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv j E y‖ ≤ ε) →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∀ x, f x = gaussianSchwartz n 1 one_pos x *
        E (gaussianSchwartzReal n 1 one_pos x)) →
      f.seminorm ℝ p q ≤ K * ε := by
  set u := gaussianSchwartzReal n 1 one_pos
  set uC := gaussianSchwartz n 1 one_pos
  set D : ℝ := max 1 (∑ i ∈ Finset.range (q + 1), u.seminorm ℝ 0 i)
  have hD1 : 1 ≤ D := le_max_left 1 _
  set K : ℝ := ∑ k ∈ Finset.range (q + 1),
    (q.choose k : ℝ) * uC.seminorm ℝ p (q - k) * ((k.factorial : ℝ) * D ^ k)
  refine ⟨K, by positivity, fun E hE ε hε hE_bd f hf => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℝ p q f (by positivity) fun x => ?_
  have hfeq : (f : EuclideanSpace ℝ (Fin n) → ℂ) = fun y => uC y * (E ∘ u) y := by
    ext y; exact hf y
  rw [hfeq]
  have hleib :=
    norm_iteratedFDeriv_mul_le (n := q) uC.smooth' (hE.comp u.smooth') x (mod_cast le_top)
  have hcomp_bd : ∀ k ≤ q, ‖iteratedFDeriv ℝ k (E ∘ u) x‖ ≤ (k.factorial : ℝ) * ε * D ^ k := by
    intro k hk
    have hu_mem : u x ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [u, gaussianSchwartzReal_apply, Set.mem_Icc]
      exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖])⟩
    refine norm_iteratedFDeriv_comp_le hE u.smooth' (mod_cast le_top) x
      (fun i hi => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hE_bd i (hi.trans hk) (u x) hu_mem)
      (fun i hi1 hik => ?_)
    have hmem : i ∈ Finset.range (q + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hik.trans hk))
    have hleD : u.seminorm ℝ 0 i ≤ D :=
      (Finset.single_le_sum (fun j _ => apply_nonneg _ _) hmem).trans (le_max_right 1 _)
    calc ‖iteratedFDeriv ℝ i u x‖
        ≤ u.seminorm ℝ 0 i := u.norm_iteratedFDeriv_le_seminorm ℝ i x
      _ ≤ D := hleD
      _ ≤ D ^ i := le_self_pow₀ hD1 (Nat.one_le_iff_ne_zero.mp hi1)
  calc ‖x‖ ^ p * ‖iteratedFDeriv ℝ q (fun y => uC y * (E ∘ u) y) x‖
      ≤ ‖x‖ ^ p * ∑ k ∈ Finset.range (q + 1),
          (q.choose k : ℝ) * ‖iteratedFDeriv ℝ k uC x‖ *
            ‖iteratedFDeriv ℝ (q - k) (E ∘ u) x‖ :=
        mul_le_mul_of_nonneg_left hleib (by positivity)
    _ = ∑ k ∈ Finset.range (q + 1),
          (q.choose k : ℝ) * (‖x‖ ^ p * ‖iteratedFDeriv ℝ k uC x‖) *
            ‖iteratedFDeriv ℝ (q - k) (E ∘ u) x‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ Finset.range (q + 1),
          (q.choose (q - k) : ℝ) * (‖x‖ ^ p * ‖iteratedFDeriv ℝ (q - k) uC x‖) *
            ‖iteratedFDeriv ℝ k (E ∘ u) x‖ := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self hkq]
    _ ≤ ∑ k ∈ Finset.range (q + 1),
          (q.choose k : ℝ) * uC.seminorm ℝ p (q - k) * ((k.factorial : ℝ) * ε * D ^ k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.choose_symm hkq]
        gcongr
        · exact uC.le_seminorm ℝ p (q - k) x
        · exact hcomp_bd k hkq
    _ = K * ε := by
        simp only [K, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring

/-- If a continuous linear functional `L` vanishes on every integer Gaussian
`gaussianSchwartz n (k + 1) _`, then `L` vanishes on any Schwartz function `h` of the form
`h x = H (‖x‖^2)` where `H : ℝ → ℂ` is smooth and vanishes on `[M, ∞)`. -/
private lemma apply_eq_zero_of_compactSupport_radialProfile {n : ℕ}
    (L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ)
    (hL : ∀ k : ℕ, L (gaussianSchwartz n (k + 1) (by positivity)) = 0)
    (H : ℝ → ℂ) (hH : ContDiff ℝ ∞ H) {M : ℝ} (_hM : 0 < M)
    (hH_zero : ∀ s : ℝ, M ≤ s → H s = 0)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hh : ∀ x : EuclideanSpace ℝ (Fin n), h x = H (‖x‖ ^ 2)) :
    L h = 0 := by
  -- Define `Ψ y = H (-log y / π) / y` for `y > 0`, `0` for `y ≤ 0`.
  let Ψ : ℝ → ℂ := fun y => if 0 < y then H (-Real.log y / Real.pi) / (y : ℂ) else 0
  set δ : ℝ := Real.exp (-Real.pi * M)
  have hδ : 0 < δ := Real.exp_pos _
  have hΨ_zero_lt : ∀ y : ℝ, y < δ → Ψ y = 0 := by
    intro y hy
    by_cases hy0 : 0 < y
    · simp only [Ψ, hy0, ↓reduceIte]
      have hlog : Real.log y < -Real.pi * M := by
        have := Real.log_lt_log hy0 hy
        rwa [Real.log_exp] at this
      have hge : M ≤ -Real.log y / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]
        linarith
      rw [hH_zero _ hge, zero_div]
    · simp [Ψ, hy0]
  have hΨ_cd : ContDiff ℝ ∞ Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y < δ
    · have hev : Ψ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_gt' δ).mem_nhds hy] with z hz
        exact hΨ_zero_lt z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hypos : 0 < y := lt_of_lt_of_le hδ (not_lt.mp hy)
      have hev : Ψ =ᶠ[𝓝 y] fun z : ℝ => H (-Real.log z / Real.pi) * ((z⁻¹ : ℝ) : ℂ) := by
        filter_upwards [(isOpen_lt' (0 : ℝ)).mem_nhds hypos] with z hz
        simp [Ψ, hz, div_eq_mul_inv]
      have hlog_cd : ContDiffAt ℝ ∞ (fun z : ℝ => -Real.log z / Real.pi) y :=
        ((Real.contDiffAt_log.mpr hypos.ne').neg).div_const Real.pi
      have hnum : ContDiffAt ℝ ∞ (fun z : ℝ => H (-Real.log z / Real.pi)) y :=
        hH.contDiffAt.comp y hlog_cd
      have hinv : ContDiffAt ℝ ∞ (fun z : ℝ => ((z⁻¹ : ℝ) : ℂ)) y :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_inv ℝ hypos.ne')
      exact (hnum.mul hinv).congr_of_eventuallyEq hev
  have hΨ_zero_deriv : ∀ j : ℕ, iteratedDeriv j Ψ 0 = 0 := by
    intro j
    have hev : Ψ =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [(isOpen_gt' δ).mem_nhds hδ] with z hz
      exact hΨ_zero_lt z hz
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have h1 : iteratedFDeriv ℝ j Ψ 0 = iteratedFDeriv ℝ j (0 : ℝ → ℂ) 0 :=
      (hev.iteratedFDeriv ℝ j).eq_of_nhds
    simp [h1]
  -- Extract continuity seminorm bound for `L`.
  let pL : Seminorm ℝ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (normSeminorm ℝ ℂ).comp (L.restrictScalars ℝ).toLinearMap
  have hpL_cont : Continuous pL := L.continuous.norm
  obtain ⟨s, C, -, hL_bound⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (EuclideanSpace ℝ (Fin n)) ℂ)
      pL hpL_cont
  set Q : ℕ := s.sup Prod.snd
  choose K hK0 hK using fun pq : ℕ × ℕ => seminorm_gaussian_mul_comp_le n pq.1 pq.2
  set Kmax : ℝ := ∑ pq ∈ s, K pq
  have hKmax0 : 0 ≤ Kmax := Finset.sum_nonneg fun pq _ => hK0 pq
  -- Show `‖L h‖ ≤ η` for every `η > 0`.
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (norm_nonneg _)
  rw [zero_add]
  set denom : ℝ := (C : ℝ) * Kmax + 1
  have hdenom : 0 < denom := by positivity
  set ε : ℝ := η / denom
  have hε : 0 < ε := div_pos hη hdenom
  obtain ⟨P, hP⟩ := exists_poly_approx_iteratedDeriv Q Ψ hΨ_cd (fun j _ => hΨ_zero_deriv j) hε
  -- Form the finite Gaussian combination `φ_P = ∑ P.coeff k • gaussianSchwartz n (k + 1) _`.
  let φP : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑ k ∈ P.support, P.coeff k • gaussianSchwartz n (k + 1) (by positivity)
  have hLφP : L φP = 0 := by
    simp only [φP, map_sum, map_smul, hL, smul_zero, Finset.sum_const_zero]
  have hdiff_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      (h - φP) x = gaussianSchwartz n 1 one_pos x *
        (Ψ (gaussianSchwartzReal n 1 one_pos x) -
          P.eval (gaussianSchwartzReal n 1 one_pos x : ℂ)) := by
    intro x
    set u : ℝ := Real.exp (-Real.pi * ‖x‖ ^ 2)
    have hu_pos : 0 < u := Real.exp_pos _
    have hu_val : gaussianSchwartzReal n 1 one_pos x = u := by
      simp [gaussianSchwartzReal_apply, u]
    have huC_val : gaussianSchwartz n 1 one_pos x = (u : ℂ) := by
      rw [gaussianSchwartz_apply_ofReal]
      simp [u]
    have hh_eq : h x = (u : ℂ) * Ψ u := by
      rw [hh x]
      simp only [Ψ, hu_pos, ↓reduceIte, u, Real.log_exp]
      have harg : -(-Real.pi * ‖x‖ ^ 2) / Real.pi = ‖x‖ ^ 2 := by
        field_simp [Real.pi_ne_zero]
      rw [harg, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hu_pos.ne')]
    have hφP_eq : φP x = (u : ℂ) * P.eval (u : ℂ) := by
      simp only [φP, sum_apply, smul_apply, smul_eq_mul, gaussianSchwartz_apply_ofReal]
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : Real.exp (-Real.pi * ((k : ℝ) + 1) * ‖x‖ ^ 2) = u * u ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hexp]
      push_cast
      ring
    rw [sub_apply, hh_eq, hφP_eq, hu_val, huC_val]
    ring
  have hE_cd : ContDiff ℝ ∞ (fun t : ℝ => Ψ t - P.eval (t : ℂ)) :=
    hΨ_cd.sub (contDiff_poly_eval P)
  have hsup_le : (s.sup (schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin n)) ℂ)) (h - φP) ≤
      Kmax * ε := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun pq hpq => ?_
    have hqQ : pq.2 ≤ Q := Finset.le_sup (f := Prod.snd) hpq
    have hle := hK pq (fun t => Ψ t - P.eval (t : ℂ)) hE_cd ε hε.le
      (fun j hj y hy => hP j (hj.trans hqQ) y hy) (h - φP) hdiff_eq
    have hK_le : K pq ≤ Kmax := Finset.single_le_sum (fun r _ => hK0 r) hpq
    exact hle.trans (mul_le_mul_of_nonneg_right hK_le hε.le)
  calc ‖L h‖ = ‖L (h - φP)‖ := by rw [map_sub, hLφP, sub_zero]
    _ = pL (h - φP) := rfl
    _ ≤ (C : ℝ) * (s.sup (schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin n)) ℂ)) (h - φP) := by
        simpa [NNReal.smul_def, smul_eq_mul] using hL_bound (h - φP)
    _ ≤ (C : ℝ) * (Kmax * ε) := mul_le_mul_of_nonneg_left hsup_le C.coe_nonneg
    _ = ((C : ℝ) * Kmax) * (η / denom) := by simp only [ε]; ring
    _ ≤ denom * (η / denom) :=
        mul_le_mul_of_nonneg_right (by simp only [denom]; linarith) (by positivity)
    _ = η := mul_div_cancel₀ η hdenom.ne'

end PolynomialApprox

/-! ### Section 5: Main density theorem and CKMRV Gaussian reduction -/

section MainTheorems

variable {n : ℕ}

/-- Helper (Steps 3–4): if `h : 𝓢(ℝⁿ, ℂ)` has a radial profile `h x = F (‖x‖^2)` that stays
smooth when multiplied by any smooth compactly supported cutoff `ψ : ℝ → ℝ`, and `L` vanishes on
all integer Gaussians, then `L h = 0`. -/
private lemma apply_eq_zero_of_entire_radialProfile_aux
    (b : ContDiffBump (0 : ℝ)) (hbIn : b.rIn = 1) (hbOut : b.rOut = 2)
    (L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ)
    (hL : ∀ k : ℕ, L (gaussianSchwartz n (k + 1) (by positivity)) = 0)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (F : ℝ → ℂ)
    (hF_eq : ∀ x : EuclideanSpace ℝ (Fin n), h x = F (‖x‖ ^ 2))
    (hF_smooth : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContDiff ℝ ∞ (fun s : ℝ => (ψ s : ℂ) * F s)) :
    L h = 0 := by
  let bumpRad : EuclideanSpace ℝ (Fin n) → ℝ := fun x => b (‖x‖ ^ 2)
  have hφ_cd : ContDiff ℝ ∞ bumpRad :=
    b.contDiff.comp (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin n))).1
  have hφ_cs : HasCompactSupport bumpRad := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 2) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hge2 : b.rOut ≤ dist (‖x‖ ^ 2) 0 := by
      rw [hbOut, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
      nlinarith
    exact hx (b.zero_of_le_dist hge2)
  have hφ_one : bumpRad =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) one_pos] with x hx
    have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hmem : ‖x‖ ^ 2 ∈ Metric.closedBall (0 : ℝ) b.rIn := by
      rw [Metric.mem_closedBall, hbIn, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
      nlinarith [norm_nonneg x]
    exact b.one_of_mem_closedBall hmem
  have htend_cut : Tendsto (fun δ : ℝ =>
      L (SchwartzMap.smulLeftCLM ℂ (fun x => bumpRad (δ • x)) h))
      (𝓝[>] (0 : ℝ)) (𝓝 (L h)) :=
    ((L.continuous.tendsto h).comp
      (SchwartzMap.tendsto_smulLeftCLM_comp_smul hφ_cd hφ_cs hφ_one h)).mono_left
      nhdsWithin_le_nhds
  refine tendsto_nhds_unique htend_cut ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  let ψ : ℝ → ℝ := fun s => b ((δ ^ 2) • s)
  have hψ_cd : ContDiff ℝ ∞ ψ := b.contDiff.comp (contDiff_id.const_smul (δ ^ 2))
  have hψ_cs : HasCompactSupport ψ :=
    b.hasCompactSupport.comp_smul (sq_pos_of_pos hδ).ne'
  have hH_cd : ContDiff ℝ ∞ (fun s : ℝ => (ψ s : ℂ) * F s) := hF_smooth ψ hψ_cd hψ_cs
  have hM : 0 < 2 / δ ^ 2 := by positivity
  have hH_zero : ∀ s : ℝ, 2 / δ ^ 2 ≤ s → (ψ s : ℂ) * F s = 0 := by
    intro s hs
    have hge2 : 2 ≤ δ ^ 2 * s := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hs
      linarith
    have hb0 : b (δ ^ 2 * s) = 0 := b.zero_of_le_dist (by
      rw [hbOut, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
      exact hge2)
    simp [ψ, smul_eq_mul, hb0]
  have hcut_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => bumpRad (δ • x)) :=
    hφ_cd.comp (contDiff_id.const_smul δ)
  have htg_cut : (fun x : EuclideanSpace ℝ (Fin n) => bumpRad (δ • x)).HasTemperateGrowth :=
    (hφ_cs.comp_smul hδ.ne').hasTemperateGrowth hcut_cd
  have hcut_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      (SchwartzMap.smulLeftCLM ℂ (fun y => bumpRad (δ • y)) h) x =
        (ψ (‖x‖ ^ 2) : ℂ) * F (‖x‖ ^ 2) := by
    intro x
    rw [SchwartzMap.smulLeftCLM_apply_apply htg_cut, hF_eq x]
    simp only [bumpRad, ψ, smul_eq_mul, norm_smul, Real.norm_of_nonneg hδ.le, mul_pow,
      Complex.real_smul]
  exact (apply_eq_zero_of_compactSupport_radialProfile L hL
    (fun s => (ψ s : ℂ) * F s) hH_cd hM hH_zero _ hcut_eq).symm

private lemma apply_eq_zero_of_entire_radialProfile
    (L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ)
    (hL : ∀ k : ℕ, L (gaussianSchwartz n (k + 1) (by positivity)) = 0)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (F : ℝ → ℂ)
    (hF_eq : ∀ x : EuclideanSpace ℝ (Fin n), h x = F (‖x‖ ^ 2))
    (hF_smooth : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContDiff ℝ ∞ (fun s : ℝ => (ψ s : ℂ) * F s)) :
    L h = 0 :=
  apply_eq_zero_of_entire_radialProfile_aux ⟨1, 2, one_pos, one_lt_two⟩ rfl rfl
    L hL h F hF_eq hF_smooth

variable [NeZero n]

/-- **Gaussian density in radial Schwartz space (integer exponents):**
any continuous linear functional `L : 𝓢(ℝⁿ, ℂ) →L[ℂ] ℂ` vanishing on every integer-exponent
Gaussian `x ↦ exp (-π * (k + 1) * ‖x‖^2)` (`k : ℕ`) vanishes on every radial Schwartz
function `f : RadialSchwartz n`. -/
theorem apply_eq_zero_of_radial_of_gaussian_nat_eq_zero
    (L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ)
    (hL : ∀ k : ℕ, L (gaussianSchwartz n (k + 1) (by positivity)) = 0)
    (f : RadialSchwartz n) :
    L f.1 = 0 := by
  let Fhat := FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  let Finv := FourierTransform.fourierInvCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  have htend_f : Tendsto (fun ε : ℝ => L (Finv (dampenGaussian (Fhat f.1) ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (L f.1)) := by
    have h1 := ((L.continuous.comp Finv.continuous).tendsto (Fhat f.1)).comp
      (tendsto_dampenGaussian_zero (Fhat f.1))
    dsimp only [Function.comp_def] at h1
    have h2 : Finv (Fhat f.1) = f.1 := by
      change 𝓕⁻ (𝓕 f.1) = f.1
      exact FourierTransform.fourierInv_fourier_eq f.1
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  suffices hstep1 : ∀ ε : ℝ, 0 < ε → L (Finv (dampenGaussian (Fhat f.1) ε)) = 0 by
    refine tendsto_nhds_unique htend_f ?_
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hstep1 ε hε).symm)
  intro ε hε
  let g := dampenGaussian (Fhat f.1) ε
  have hg_rad : Radial g := by
    intro x y hxy
    simp only [g, dampenGaussian_apply, hxy]
    have hfrad : Radial (Fhat f.1) := f.2.fourier
    rw [hfrad x y hxy]
  have hg_decay : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖g ξ‖ ≤ (Fhat f.1).seminorm ℝ 0 0 * Real.exp (-Real.pi * ε ^ 2 * ‖ξ‖ ^ 2) := by
    intro ξ
    rw [show g ξ = Real.exp (-Real.pi * ε ^ 2 * ‖ξ‖ ^ 2) • (Fhat f.1) ξ from
      dampenGaussian_apply _ _ _, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((Fhat f.1).norm_le_seminorm ℝ ξ) (Real.exp_nonneg _)
  obtain ⟨F, hF_eq, hF_smooth⟩ := exists_entire_radialProfile_of_gaussian_bound g hg_rad
    (sq_pos_of_pos hε) (apply_nonneg _ _) hg_decay
  exact apply_eq_zero_of_entire_radialProfile L hL (Finv g) F hF_eq hF_smooth

/-- **Gaussian density in radial Schwartz space:**
any continuous linear functional `L : 𝓢(ℝⁿ, ℂ) →L[ℂ] ℂ` vanishing on all real Gaussians
`gaussianSchwartz n t ht` (`t > 0`) vanishes on every radial Schwartz function
`f : RadialSchwartz n`. -/
theorem apply_eq_zero_of_radial_of_gaussian_eq_zero
    (L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ)
    (hL : ∀ (t : ℝ) (ht : 0 < t), L (gaussianSchwartz n t ht) = 0)
    (f : RadialSchwartz n) :
    L f.1 = 0 :=
  apply_eq_zero_of_radial_of_gaussian_nat_eq_zero L (fun k => hL (k + 1) (by positivity)) f

/-- **CKMRV reduction to real-Gaussian reproduction:**
given `+1` and `-1` Fourier eigenfunction interpolation bases `Bpos : EigenInterpBasis n k₀ 1`
and `Bneg : EigenInterpBasis n k₀ (-1)`, if every real Gaussian `gaussianSchwartz n t ht`
(`t > 0`) is pointwise reproduced by `(Bpos, Bneg)`, then `CKMRV n k₀` holds. -/
theorem ckmrv_of_eigen_bases_and_gaussian_reproduction {k₀ : ℕ}
    (Bpos : EigenInterpBasis n k₀ 1) (Bneg : EigenInterpBasis n k₀ (-1))
    (hgauss : ∀ (t : ℝ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)),
      let g : RadialSchwartz n := ⟨gaussianSchwartz n t ht, gaussianSchwartz_radial n t ht⟩
      g.1 x = (reconstructFromSamples Bpos Bneg (forwardMap n k₀ g)).1 x) :
    CKMRV n k₀ := by
  refine ckmrv_of_eigen_bases_and_remainder_zero Bpos Bneg fun x f => ?_
  refine apply_eq_zero_of_radial_of_gaussian_eq_zero (interpRemainderCLM Bpos Bneg x)
    (fun t ht => ?_) f
  let g : RadialSchwartz n := ⟨gaussianSchwartz n t ht, gaussianSchwartz_radial n t ht⟩
  rw [interpRemainderCLM_apply Bpos Bneg x g]
  exact sub_eq_zero.mpr (hgauss t ht x)

end MainTheorems

end MathlibExt.Analysis.Fourier.RadialGaussianDensity
