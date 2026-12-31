/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D

/-!
# Third-order remainder of the inverse launch map in box units (rung K2B-4, curve comparison)

The ray bounds of `BoxKernelRayBounds3D` need the true launch map to agree with its own-point
second-order model up to `O(x_j |Δ|³)` in box units (plan step 2 of `HANDOFF_K2B4.md`). With the
uniform third-derivative bound `M₃` of `CurvedKernelC3Bounds3D.exists_uniform_C3` (#1750), this is
Taylor's theorem plus the box scaling:

* `taylor2_remainder_le`: if `f` is `C³` along the segment `[x, x + y]` with `‖D³f‖ ≤ M` there,
  then `‖f (x + y) − taylor2 f x y‖ ≤ (M/2) ‖y‖³`, where `taylor2 f x y = Σ_{k<3} Dᵏf(x)(y,…,y)/k!`.
* `box_taylor_remainder_le` (headline): for `ψ : E3 × E3 → E3` and the box scale
  `s = (a t², t, t)` with `a t ≤ 1`, the remainder of `Δ ↦ ψ(z, z + diag(s) Δ)` after its
  second-order Taylor polynomial, read back in box units by `diag(s)⁻¹`, is at most
  `M/(2a) · t · ‖Δ‖³`. With `t = x_j`, `a = 1/ρ_j` this is `(M ρ_j / 2) x_j ‖Δ‖³`: the `O(x_j |Δ|³)`
  of the paper answer. The second-order polynomial is the own-point model (its normal part is the
  bend at `z`, its other parts carry a factor `t`); identifying it with `frozenPsi` term by term
  is the next step and is not done here.
-/

@[expose] public section

noncomputable section

open Set Nat
open scoped Interval
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.BoxCurveTaylor3D

/-- The second-order Taylor polynomial `Σ_{k<3} Dᵏf(x)(y,…,y)/k!`. -/
def taylor2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (x y : E) : F :=
  ∑ k ∈ Finset.range 3, (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y)

/-- **Third-order Taylor remainder.** -/
theorem taylor2_remainder_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x y : E} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f (x + t • y))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x + t • y)‖ ≤ M) :
    ‖f (x + y) - taylor2 f x y‖ ≤ M / 2 * ‖y‖ ^ 3 := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := f) (x := x) (y := y)
    (fun t ht => hf t ht)
  rw [h, taylor2, add_sub_cancel_left, norm_smul]
  have hpt : ∀ t ∈ Ι (0 : ℝ) 1,
      ‖(1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) f (x + t • y) (fun _ => y)‖ ≤ M * ‖y‖ ^ 3 := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have h1 : |1 - t| ^ 2 ≤ 1 := by
      rw [abs_of_nonneg (by linarith [ht.2])]; nlinarith [ht.1, ht.2]
    have h2 : ‖iteratedFDeriv ℝ 3 f (x + t • y) (fun _ => y)‖ ≤ M * ‖y‖ ^ 3 := by
      calc _ ≤ ‖iteratedFDeriv ℝ 3 f (x + t • y)‖ * ∏ _i : Fin 3, ‖y‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 3 f (x + t • y)‖ * ‖y‖ ^ 3 := by simp
        _ ≤ M * ‖y‖ ^ 3 := by gcongr; exact hM t htI
    calc |1 - t| ^ 2 * ‖iteratedFDeriv ℝ (2 + 1) f (x + t • y) (fun _ => y)‖
        ≤ 1 * (M * ‖y‖ ^ 3) := by
          gcongr
      _ = M * ‖y‖ ^ 3 := one_mul _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simp only [sub_zero, abs_one, mul_one] at hI
  have h2f : ((2 ! : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num [Nat.factorial]
  rw [Real.norm_eq_abs, abs_inv, Nat.abs_cast, h2f]
  calc 1 / 2 * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) f (x + t • y)
        (fun _ => y)‖ ≤ 1 / 2 * (M * ‖y‖ ^ 3) := by gcongr
    _ = M / 2 * ‖y‖ ^ 3 := by ring

/-- A diagonal map with all entries of size `≤ c` has norm `≤ c`. -/
theorem norm_diagLin_le {d : Fin 3 → ℝ} {c : ℝ} (hd : ∀ i, |d i| ≤ c) (v : E3) :
    ‖diagLin d v‖ ≤ c * ‖v‖ := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hd 0)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hc,
    ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagLin_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs]
  have : (d i) ^ 2 ≤ c ^ 2 := by
    have := hd i; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- **The launch inverse in box units agrees with its second-order model up to
`M/(2a) · t · ‖Δ‖³`.** Here `s = (a t², t, t)` is the box scale, `a t ≤ 1`, and `ψ` is `C³` with
`‖D³ψ‖ ≤ M` along the segment from `(z, z)` to `(z, z + diag(s) Δ)`. -/
theorem box_taylor_remainder_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M) :
    ‖diagLin (fun i => (boxScaleA a t i)⁻¹)
        (ψ (z, z + diagLin (boxScaleA a t) Δ) -
          taylor2 ψ (z, z) ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤
      M / (2 * a) * t * ‖Δ‖ ^ 3 := by
  set D := diagLin (boxScaleA a t) Δ
  have hR := taylor2_remainder_le hψ hM
  have hpair : ((z, z) : E3 × E3) + ((0 : E3), D) = (z, z + D) := by ext <;> simp
  rw [hpair] at hR
  have hn : ‖((0 : E3), D)‖ = ‖D‖ := by simp [Prod.norm_def]
  rw [hn] at hR
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hat2 : 0 < a * t ^ 2 := by positivity
  -- box scale entries are at most t, inverse entries at most 1/(a t²)
  have hs : ∀ i, |boxScaleA a t i| ≤ t := by
    intro i; fin_cases i <;> simp [boxScaleA, abs_of_pos ht, abs_of_pos hat2]; nlinarith
  have hge : ∀ i, a * t ^ 2 ≤ boxScaleA a t i := by
    intro i; fin_cases i <;> simp [boxScaleA] <;> nlinarith
  have hsi : ∀ i, |(boxScaleA a t i)⁻¹| ≤ (a * t ^ 2)⁻¹ := by
    intro i
    rw [abs_inv, abs_of_pos (hat2.trans_le (hge i))]
    exact inv_anti₀ hat2 (hge i)
  have hD : ‖D‖ ≤ t * ‖Δ‖ := norm_diagLin_le hs Δ
  calc _ ≤ (a * t ^ 2)⁻¹ * ‖ψ (z, z + D) - taylor2 ψ (z, z) ((0 : E3), D)‖ :=
        norm_diagLin_le hsi _
    _ ≤ (a * t ^ 2)⁻¹ * (M / 2 * ‖D‖ ^ 3) := by gcongr
    _ ≤ (a * t ^ 2)⁻¹ * (M / 2 * (t * ‖Δ‖) ^ 3) := by gcongr
    _ = M / (2 * a) * t * ‖Δ‖ ^ 3 := by field_simp

end MathlibExt.Analysis.Scattering.BoxCurveTaylor3D
