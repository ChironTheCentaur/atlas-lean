/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Ray bounds for the box kernel from the own-point factor form (rung K2B-4, assembly half)

The bridge to operator bounds (`curveShape_rate_C1`, `CurveShapeRateKernel3D`) needs, for each
box entry, a numerator `g(Z, Y) = |Z - Y|² (k^box - k^froz)(Z, Y)` that is `C¹` off the
diagonal, vanishes on it, is continuous along rays, has ray derivative `≤ ε e^{-cr}`, tends to `0`
along rays, and has full gradient `‖Dg‖ ≤ B' e^{-(c/2)|Z - Y|}`.

With the frozen model `K_{p(Z)}` taken at the OUTPUT point's own data, write `g = M · E` with
`M = |Δ|² G_{p(Z)}(Δ)` for a POSITIVE scalar Gaussian envelope `G` of the frozen kernel (bounded
after the factor `|Δ|²`, homogeneous of degree `0` at `Δ = 0`) and, entry by entry,
`E_ij = |Δ|² (k^box − K_{p(Z)})_ij / M`. Do not take `M` to be a frozen entry itself with a
relative remainder: the `6 × 6` entries change sign and vanish on sets of directions, and the
true kernel's zeros move, so `(k^box − K)/K` is unbounded there (review note E1, REVIEW_1746).
In this absolute form `E` is `O(x_j |Δ|)` (the paper answer in `HANDOFF_K2B4.md`, checked to third
order symbolically in `kernel2box/k2b4/series_check.py`). This module proves the assembly step:

* `ray_bounds_of_factor` (headline): bounds `|M| w ≤ A e^{-2c d}`,
  `‖DM‖ w ≤ A e^{-2c d} (1 + d⁻¹)`, `|E| ≤ C x d w`, `‖DE‖ ≤ C x w` (`d = |Z - Y|`, `w` the
  polynomial weight that `M`'s Gaussian absorbs) give EVERY hypothesis of `curveShape_rate_C1`
  for `g = numer M E`, with `ε = B' = A C x (2 + 1/c)`. So `ε` and `B'` are `O(x)`: linear in
  the remainder's size `x`, as the operator bridge (#1743) assumes.
* `numer_ray_discontinuous` (control): a numerator that does NOT vanish at `Δ → 0` but has a
  direction-dependent limit there (what freezing at the box centre instead of the own point
  produces) is not continuous along rays, so it fails the bridge's `hcont`.

## Scope

The four factor bounds are hypotheses here. Supplying them for the true kernel needs the curve
comparison in box units with a remainder `O(x_j |Δ|³)`, i.e. `C³` bounds on the launch map
(condition C1 of `HANDOFF_K2B4.md`, an upgrade of B1's `C²` bounds, owned elsewhere).
-/

@[expose] public section

noncomputable section

open Real Filter Topology Set

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.BoxKernelRayBounds3D

/-- The numerator `M · E` off the diagonal, `0` on it. -/
def numer (M E : E3 × E3 → ℝ) (p : E3 × E3) : ℝ := if p.1 = p.2 then 0 else M p * E p

theorem numer_diag (M E : E3 × E3 → ℝ) (x : E3) : numer M E (x, x) = 0 := by simp [numer]

theorem numer_eventuallyEq (M E : E3 × E3 → ℝ) {p : E3 × E3} (hp : p.1 ≠ p.2) :
    numer M E =ᶠ[𝓝 p] fun q => M q * E q := by
  have ho : IsOpen {q : E3 × E3 | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  filter_upwards [ho.mem_nhds hp] with q hq
  simp [numer, show q.1 ≠ q.2 from hq]

theorem norm_ray {x ω : E3} (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖(x, x - r • ω).1 - (x, x - r • ω).2‖ = r := by
  simp [norm_smul, hω, abs_of_nonneg hr]

theorem ray_ne {x ω : E3} (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 < r) :
    (x, x - r • ω).1 ≠ (x, x - r • ω).2 := by
  intro h
  have := norm_ray (x := x) hω hr.le
  rw [h, sub_self, norm_zero] at this
  exact hr.ne this

theorem hasDerivAt_ray (x ω : E3) (r : ℝ) :
    HasDerivAt (fun r : ℝ => ((x, x - r • ω) : E3 × E3)) ((0, -ω) : E3 × E3) r := by
  have h1 : HasDerivAt (fun _ : ℝ => x) 0 r := hasDerivAt_const r x
  have h2 : HasDerivAt (fun r : ℝ => x - r • ω) (-ω) r := by
    have := ((hasDerivAt_id r).smul_const ω).const_sub x
    simpa using this
  exact h1.prodMk h2

/-- `(c d) e^{-cd} ≤ 1`, so `d e^{-2cd} ≤ c⁻¹ e^{-cd}`. -/
theorem mul_exp_two_le {c d : ℝ} (hc : 0 < c) (_hd : 0 ≤ d) :
    d * rexp (-(2 * c * d)) ≤ c⁻¹ * rexp (-(c * d)) := by
  have h1 : c * d + 1 ≤ rexp (c * d) := add_one_le_exp _
  have he : rexp (-(2 * c * d)) = rexp (-(c * d)) * rexp (-(c * d)) := by
    rw [← Real.exp_add]; ring_nf
  have hp : 0 < rexp (-(c * d)) := exp_pos _
  have hinv : rexp (c * d) * rexp (-(c * d)) = 1 := by rw [← Real.exp_add]; simp
  have key : c * (d * rexp (-(c * d))) ≤ 1 := by nlinarith
  have : d * rexp (-(c * d)) ≤ c⁻¹ := by
    calc d * rexp (-(c * d)) = c⁻¹ * (c * (d * rexp (-(c * d)))) := by field_simp
      _ ≤ c⁻¹ * 1 := by gcongr
      _ = c⁻¹ := mul_one _
  rw [he]; nlinarith

/-- `(d + 2) e^{-2cd} ≤ (2 + c⁻¹) e^{-cd}`. -/
theorem add_two_mul_exp_le {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    (d + 2) * rexp (-(2 * c * d)) ≤ (2 + c⁻¹) * rexp (-(c * d)) := by
  have h1 := mul_exp_two_le hc hd
  have h2 : rexp (-(2 * c * d)) ≤ rexp (-(c * d)) :=
    exp_le_exp.2 (by nlinarith)
  nlinarith

/-- Size of the numerator off the diagonal: `|M E| ≤ A C x d e^{-2cd}`. -/
theorem abs_numer_le {M E w : E3 × E3 → ℝ} {A C x c : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x)
    {p : E3 × E3} (hp : p.1 ≠ p.2)
    (hM : |M p| * w p ≤ A * rexp (-(2 * c * ‖p.1 - p.2‖)))
    (hE : |E p| ≤ C * x * ‖p.1 - p.2‖ * w p) :
    |numer M E p| ≤ A * C * x * ‖p.1 - p.2‖ * rexp (-(2 * c * ‖p.1 - p.2‖)) := by
  have hd := norm_nonneg (p.1 - p.2)
  simp only [numer, hp, ite_false, abs_mul]
  calc |M p| * |E p| ≤ |M p| * (C * x * ‖p.1 - p.2‖ * w p) :=
        mul_le_mul_of_nonneg_left hE (abs_nonneg _)
    _ = C * x * ‖p.1 - p.2‖ * (|M p| * w p) := by ring
    _ ≤ C * x * ‖p.1 - p.2‖ * (A * rexp (-(2 * c * ‖p.1 - p.2‖))) := by gcongr
    _ = _ := by ring

/-- Gradient of the numerator off the diagonal: `‖D(M E)‖ ≤ A C x (d + 2) e^{-2cd}`. -/
theorem norm_fderiv_numer_le {M E w : E3 × E3 → ℝ} {A C x c : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x)
    {p : E3 × E3} (hp : p.1 ≠ p.2) (hMd : DifferentiableAt ℝ M p) (hEd : DifferentiableAt ℝ E p)
    (hM : |M p| * w p ≤ A * rexp (-(2 * c * ‖p.1 - p.2‖)))
    (hDM : ‖fderiv ℝ M p‖ * w p ≤ A * rexp (-(2 * c * ‖p.1 - p.2‖)) * (1 + ‖p.1 - p.2‖⁻¹))
    (hE : |E p| ≤ C * x * ‖p.1 - p.2‖ * w p)
    (hDE : ‖fderiv ℝ E p‖ ≤ C * x * w p) :
    ‖fderiv ℝ (numer M E) p‖ ≤
      A * C * x * (‖p.1 - p.2‖ + 2) * rexp (-(2 * c * ‖p.1 - p.2‖)) := by
  have hd0 : ‖p.1 - p.2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hp)
  have hd := norm_nonneg (p.1 - p.2)
  set d := ‖p.1 - p.2‖ with hdd
  set e := rexp (-(2 * c * d))
  rw [(numer_eventuallyEq M E hp).fderiv_eq, fderiv_fun_mul hMd hEd]
  have t1 : ‖M p • fderiv ℝ E p‖ ≤ A * C * x * e := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |M p| * ‖fderiv ℝ E p‖ ≤ |M p| * (C * x * w p) :=
          mul_le_mul_of_nonneg_left hDE (abs_nonneg _)
      _ = C * x * (|M p| * w p) := by ring
      _ ≤ C * x * (A * e) := by gcongr
      _ = _ := by ring
  have t2 : ‖E p • fderiv ℝ M p‖ ≤ A * C * x * (d + 1) * e := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |E p| * ‖fderiv ℝ M p‖ ≤ (C * x * d * w p) * ‖fderiv ℝ M p‖ :=
          mul_le_mul_of_nonneg_right hE (norm_nonneg _)
      _ = C * x * d * (‖fderiv ℝ M p‖ * w p) := by ring
      _ ≤ C * x * d * (A * e * (1 + d⁻¹)) := by gcongr
      _ = A * C * x * (d * (1 + d⁻¹)) * e := by ring
      _ = A * C * x * (d + 1) * e := by rw [mul_add, mul_one, mul_inv_cancel₀ hd0]
  calc ‖M p • fderiv ℝ E p + E p • fderiv ℝ M p‖
      ≤ ‖M p • fderiv ℝ E p‖ + ‖E p • fderiv ℝ M p‖ := norm_add_le _ _
    _ ≤ A * C * x * e + A * C * x * (d + 1) * e := add_le_add t1 t2
    _ = A * C * x * (d + 2) * e := by ring

/-- **Ray bounds from the own-point factor form (K2B-4 assembly).** If the numerator is
`M · E` with `M = |Δ|² G_{p(Z)}` (`G` a positive Gaussian envelope of the own-point frozen
kernel) and `E = |Δ|² (k^box − K_{p(Z)}) / M` the absolute remainder in units of `M`,
and (`d = |Z - Y|`, `w` a weight absorbed by `M`)
`|M| w ≤ A e^{-2cd}`, `‖DM‖ w ≤ A e^{-2cd} (1 + d⁻¹)`, `|E| ≤ C x d w`, `‖DE‖ ≤ C x w`,
then `g = numer M E` meets every hypothesis of `curveShape_rate_C1` with
`ε = B' = A C x (2 + c⁻¹)`: linear in the remainder size `x`. -/
theorem ray_bounds_of_factor {M E w : E3 × E3 → ℝ} {A C x c : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 0 ≤ x) (hc : 0 < c)
    (hMs : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 M p)
    (hEs : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 E p)
    (hM : ∀ p : E3 × E3, p.1 ≠ p.2 → |M p| * w p ≤ A * rexp (-(2 * c * ‖p.1 - p.2‖)))
    (hDM : ∀ p : E3 × E3, p.1 ≠ p.2 →
      ‖fderiv ℝ M p‖ * w p ≤ A * rexp (-(2 * c * ‖p.1 - p.2‖)) * (1 + ‖p.1 - p.2‖⁻¹))
    (hE : ∀ p : E3 × E3, p.1 ≠ p.2 → |E p| ≤ C * x * ‖p.1 - p.2‖ * w p)
    (hDE : ∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ E p‖ ≤ C * x * w p) :
    0 ≤ A * C * x * (2 + c⁻¹) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 (numer M E) p) ∧
    (∀ z, numer M E (z, z) = 0) ∧
    (∀ z ω : E3, ‖ω‖ = 1 → ContinuousOn (fun r : ℝ => numer M E (z, z - r • ω)) (Ici 0)) ∧
    (∀ z ω : E3, ‖ω‖ = 1 → ∀ r : ℝ, 0 < r →
      |deriv (fun r : ℝ => numer M E (z, z - r • ω)) r| ≤
        A * C * x * (2 + c⁻¹) * rexp (-(c * r))) ∧
    (∀ z ω : E3, ‖ω‖ = 1 → Tendsto (fun r : ℝ => numer M E (z, z - r • ω)) atTop (𝓝 0)) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 →
      ‖fderiv ℝ (numer M E) p‖ ≤ A * C * x * (2 + c⁻¹) * rexp (-(c / 2 * ‖p.1 - p.2‖))) := by
  have hK : 0 ≤ A * C * x * (2 + c⁻¹) := by positivity
  have hs : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 (numer M E) p := fun p hp =>
    ((hMs p hp).mul (hEs p hp)).congr_of_eventuallyEq (numer_eventuallyEq M E hp)
  -- gradient at rate c
  have hDc : ∀ p : E3 × E3, p.1 ≠ p.2 →
      ‖fderiv ℝ (numer M E) p‖ ≤ A * C * x * (2 + c⁻¹) * rexp (-(c * ‖p.1 - p.2‖)) := by
    intro p hp
    have h := norm_fderiv_numer_le hC hx hp ((hMs p hp).differentiableAt (by norm_num))
      ((hEs p hp).differentiableAt (by norm_num)) (hM p hp) (hDM p hp) (hE p hp) (hDE p hp)
    have h2 := add_two_mul_exp_le hc (norm_nonneg (p.1 - p.2))
    have hACx : 0 ≤ A * C * x := by positivity
    calc _ ≤ _ := h
      _ = A * C * x * ((‖p.1 - p.2‖ + 2) * rexp (-(2 * c * ‖p.1 - p.2‖))) := by ring
      _ ≤ A * C * x * ((2 + c⁻¹) * rexp (-(c * ‖p.1 - p.2‖))) := by gcongr
      _ = _ := by ring
  -- size along rays: |g(x, x - r ω)| ≤ A C x r
  have hray : ∀ x' ω : E3, ‖ω‖ = 1 → ∀ r : ℝ, 0 ≤ r →
      |numer M E (x', x' - r • ω)| ≤ A * C * x * c⁻¹ * rexp (-(c * r)) ∧
      |numer M E (x', x' - r • ω)| ≤ A * C * x * r := by
    intro x' ω hω r hr
    rcases hr.eq_or_lt with h0 | hpos
    · subst h0
      rw [show numer M E (x', x' - (0 : ℝ) • ω) = 0 by simp [numer], abs_zero]
      exact ⟨by positivity, by positivity⟩
    have hp := ray_ne (x := x') hω hpos
    have h := abs_numer_le hC hx hp (hM _ hp) (hE _ hp)
    rw [norm_ray hω hr] at h
    have hACx : 0 ≤ A * C * x := by positivity
    constructor
    · calc _ ≤ _ := h
        _ = A * C * x * (r * rexp (-(2 * c * r))) := by ring
        _ ≤ A * C * x * (c⁻¹ * rexp (-(c * r))) :=
          mul_le_mul_of_nonneg_left (mul_exp_two_le hc hr) hACx
        _ = _ := by ring
    · calc _ ≤ _ := h
        _ ≤ A * C * x * r * 1 := by
          gcongr; exact exp_le_one_iff.2 (by nlinarith)
        _ = _ := mul_one _
  refine ⟨hK, hs, numer_diag M E, ?_, ?_, ?_, ?_⟩
  · -- continuity along rays
    intro x' ω hω r hr
    rcases (mem_Ici.1 hr).eq_or_lt with h0 | hpos
    · subst h0
      change Tendsto _ _ (𝓝 (numer M E (x', x' - (0 : ℝ) • ω)))
      rw [show numer M E (x', x' - (0 : ℝ) • ω) = 0 by simp [numer]]
      have ht : Tendsto (fun r : ℝ => A * C * x * r) (𝓝[Ici 0] 0) (𝓝 0) := by
        have : Tendsto (fun r : ℝ => A * C * x * r) (𝓝 0) (𝓝 (A * C * x * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.norm_eq_abs]; exact (hray x' ω hω t ht).2
    · exact ((hs _ (ray_ne hω hpos)).differentiableAt (by norm_num)).comp r
        (hasDerivAt_ray x' ω r).differentiableAt |>.continuousAt.continuousWithinAt
  · -- ray derivative
    intro x' ω hω r hr
    have hp := ray_ne (x := x') hω hr
    have hgd := (hs _ hp).differentiableAt (by norm_num)
    have hder := hgd.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_ray x' ω r)
    change |deriv (numer M E ∘ fun r : ℝ => ((x', x' - r • ω) : E3 × E3)) r| ≤ _
    rw [hder.deriv]
    have hn : ‖((0, -ω) : E3 × E3)‖ = 1 := by simp [Prod.norm_def, hω]
    calc |(fderiv ℝ (numer M E) (x', x' - r • ω)) ((0, -ω) : E3 × E3)|
        ≤ ‖fderiv ℝ (numer M E) (x', x' - r • ω)‖ * ‖((0, -ω) : E3 × E3)‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (numer M E) (x', x' - r • ω)‖ := by rw [hn, mul_one]
      _ ≤ _ := by have := hDc _ hp; rwa [norm_ray hω hr.le] at this
  · -- decay along rays
    intro x' ω hω
    have hexp : Tendsto (fun r : ℝ => A * C * x * c⁻¹ * rexp (-(c * r))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => -(c * r)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
      have := (Real.tendsto_exp_atBot.comp h1).const_mul (A * C * x * c⁻¹)
      simpa using this
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [Real.norm_eq_abs]; exact (hray x' ω hω r hr).1
  · -- full gradient at rate c/2
    intro p hp
    calc _ ≤ _ := hDc p hp
      _ ≤ _ := by
        gcongr
        have := norm_nonneg (p.1 - p.2)
        nlinarith

/-! ## Control -/

/-- **Control: centre freezing fails continuity along rays.** A numerator with a
direction-dependent limit at `Δ → 0` (here `g = Δ₀ / |Δ|`, the shape that freezing at the box
centre leaves, since its remainder does not vanish at `Δ = 0`) is `1` on the ray in direction
`-e₀` but `0` at its base point, so it is not continuous on `[0, ∞)` along that ray. -/
theorem numer_ray_discontinuous :
    ¬ ContinuousOn (fun r : ℝ => numer (fun p => (p.1 - p.2) 0 / ‖p.1 - p.2‖) (fun _ => 1)
      ((0 : E3), (0 : E3) - r • EuclideanSpace.single 0 1)) (Ici 0) := by
  intro h
  set f := fun r : ℝ => numer (fun p => (p.1 - p.2) 0 / ‖p.1 - p.2‖) (fun _ => 1)
      ((0 : E3), (0 : E3) - r • EuclideanSpace.single 0 1)
  have hone : ∀ r : ℝ, 0 < r → f r = 1 := by
    intro r hr
    have hne : ((0 : E3), (0 : E3) - r • EuclideanSpace.single 0 1).1 ≠
        ((0 : E3), (0 : E3) - r • EuclideanSpace.single 0 1).2 :=
      ray_ne (by simp) hr
    simp only [f, numer, hne, ite_false, mul_one]
    have hn := norm_ray (x := (0 : E3)) (ω := EuclideanSpace.single 0 1) (by simp) hr.le
    rw [hn]; simp [hr.ne']
  have hzero : f 0 = 0 := by simp [f, numer]
  have hc := (h 0 self_mem_Ici).mono (Ioi_subset_Ici_self)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr => (hone r hr).symm)
  have := tendsto_nhds_unique hc hlim
  rw [hzero] at this; exact zero_ne_one this

end MathlibExt.Analysis.Scattering.BoxKernelRayBounds3D
