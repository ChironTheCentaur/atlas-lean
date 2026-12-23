/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Isakov's singular-solution argument for a curved jump interface in 3D (AH86, rung 1)

Isakov (Comm. Pure Appl. Math. 41 (1988) 865–877) proves that a jump interface `∂D` in a
conductivity `γ = γ₀ + χ_D (γ_D - γ₀)` is determined by the Dirichlet-to-Neumann map. The
argument has two analytic ingredients (as summarised by Alessandrini–Di Cristo 2004): Runge
approximation, and solutions with a Green-function singularity whose pole `y` approaches a
boundary point `x₀ ∈ ∂D₁ \ D̄₂`. Plugged into the Alessandrini identity
`∫_Ω (γ₁ - γ₂) ∇G₁(·, y) · ∇G₂(·, y) = 0`, the part of the integral over `D₁` near `x₀` blows up
like the energy `∫_{D₁ ∩ B} |∇Φ(x - y)|² dx` of the Newtonian kernel `Φ(x) = 1/(4π|x|)`, while
everything else stays bounded. This file proves that mechanism.

* `fundSol`, `norm_fderiv_fundSol_sq`: `|∇Φ(x)|² = 1/(16π²|x|⁴)` (`singKernel`).
* `IsCorkscrewAt`: an interior corkscrew condition at a boundary point (Lipschitz and `C¹`
  domains satisfy it); `isCorkscrewAt_ball` shows the unit ball (a curved interface) satisfies
  it at every boundary point, and `IsCorkscrewAt.inter_ball` localises it.
* `singKernel_lintegral_lower`: blow-up `∫_D |∇Φ(x - y)|² ≥ blowConst κ / |y - x₀|`, an
  explicit constant, for every pole `y` near a corkscrew point `x₀`.
* `singKernel_lintegral_upper`: the same energy is bounded over a set at distance `2δ` from `x₀`.
* `isakov_pointwise_exclusion`: the contradiction step. If an Alessandrini-type identity
  `∫_Ω w_y = 0` holds for a family of poles accumulating at `x₀`, `σ w_y ≥ c |∇Φ(· - y)|²` on
  `D₁` near `x₀` (either sign `σ = ±1` of the jump), and `w_y` has bounded `L¹` mass elsewhere,
  then no such family exists.
* `IsakovSingularData`, `isakov_frontier_subset_closure`: the packaged form. If every point of
  `∂D₁` outside `D̄₂` carries such data and `D₁` is corkscrew there, then `∂D₁ ⊆ D̄₂`.

## Scope (what is NOT proved here)

The singular solutions `G_j` of `div(γ_j ∇·) = 0`, the Runge step that makes the identity hold
for them, the comparability `∇G₁ · ∇G₂ ≈ |∇Φ|²` inside `D₁`, and the topological step using that
`Ω \ D̄` is connected are not proved; they are the fields of `IsakovSingularData`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D

open MeasureTheory Filter Topology Metric Set Real

/-- Euclidean 3-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The Newtonian kernel -/

/-- The Newtonian fundamental solution `Φ(x) = 1/(4π|x|)` of `-Δ` in `ℝ³`. -/
def fundSol (x : R3) : ℝ := (4 * π)⁻¹ * ‖x‖⁻¹

/-- The singular energy density `|∇Φ(x - y)|² = 1/(16π²|x - y|⁴)` for a pole at `y`. -/
def singKernel (y x : R3) : ℝ := 1 / (16 * π ^ 2 * ‖x - y‖ ^ 4)

theorem singKernel_nonneg (y x : R3) : 0 ≤ singKernel y x := by
  unfold singKernel; positivity

theorem hasFDerivAt_fundSol {x : R3} (hx : x ≠ 0) :
    HasFDerivAt fundSol ((4 * π)⁻¹ • ((-(1 / (2 * √(‖x‖ ^ 2))) / (√(‖x‖ ^ 2)) ^ 2) •
      (2 • innerSL ℝ x))) x := by
  have hu0 : 0 < ‖x‖ ^ 2 := by positivity
  have hu : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hg : HasDerivAt (fun u : ℝ => (√u)⁻¹) (-(1 / (2 * √(‖x‖ ^ 2))) / (√(‖x‖ ^ 2)) ^ 2)
      (‖x‖ ^ 2) := (Real.hasDerivAt_sqrt hu0.ne').inv (Real.sqrt_ne_zero'.mpr hu0)
  have hc := (hg.comp_hasFDerivAt x hu).const_mul (4 * π)⁻¹
  have hfun : fundSol = fun y : R3 => (4 * π)⁻¹ * ((fun u : ℝ => (√u)⁻¹) ∘
      fun y : R3 => ‖y‖ ^ 2) y := by
    funext y; simp [fundSol, Real.sqrt_sq (norm_nonneg y)]
  rw [hfun]
  exact hc

theorem norm_fderiv_fundSol_sq {x : R3} (hx : x ≠ 0) :
    ‖fderiv ℝ fundSol x‖ ^ 2 = singKernel 0 x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h2 : (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  rw [(hasFDerivAt_fundSol hx).fderiv, h2, norm_smul, norm_smul, norm_smul, innerSL_apply_norm,
    Real.sqrt_sq hx0.le]
  unfold singKernel
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (4 * π)⁻¹), abs_div, abs_neg, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ‖x‖)), abs_of_pos hx0,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  field_simp
  ring

/-- The kernel is translation covariant: `|∇Φ(x - y)|² = singKernel y x`. -/
theorem singKernel_eq_sub (y x : R3) : singKernel y x = singKernel 0 (x - y) := by
  simp [singKernel]

/-! ### Corkscrew points -/

/-- `D` has an interior corkscrew at `x₀` with aperture `κ` up to scale `r₀`: at every scale
`s ≤ r₀` there is a ball of radius `κ s` inside `D` whose centre is within `s` of `x₀`. -/
def IsCorkscrewAt (D : Set R3) (x₀ : R3) (κ r₀ : ℝ) : Prop :=
  0 < κ ∧ 0 < r₀ ∧ ∀ s : ℝ, 0 < s → s ≤ r₀ → ∃ z : R3, dist z x₀ ≤ s ∧ ball z (κ * s) ⊆ D

theorem IsCorkscrewAt.inter_ball {D : Set R3} {x₀ : R3} {κ r₀ : ℝ} (h : IsCorkscrewAt D x₀ κ r₀)
    (hκ : κ ≤ 1) {r : ℝ} (hr : 0 < r) : IsCorkscrewAt (D ∩ ball x₀ r) x₀ κ (min r₀ (r / 2)) := by
  obtain ⟨hκ0, hr₀, hc⟩ := h
  refine ⟨hκ0, lt_min hr₀ (by linarith), fun s hs hsr => ?_⟩
  obtain ⟨z, hz, hball⟩ := hc s hs (hsr.trans (min_le_left _ _))
  refine ⟨z, hz, fun x hx => ⟨hball hx, ?_⟩⟩
  have hs2 : s ≤ r / 2 := hsr.trans (min_le_right _ _)
  rw [mem_ball] at hx ⊢
  have : κ * s ≤ s := by nlinarith
  linarith [dist_triangle x z x₀]

/-- **Witness (curved interface):** the open unit ball is corkscrew at every point of the unit
sphere, with aperture `1/2` up to scale `1`. -/
theorem isCorkscrewAt_ball {x₀ : R3} (hx₀ : ‖x₀‖ = 1) :
    IsCorkscrewAt (ball (0 : R3) 1) x₀ (1 / 2) 1 := by
  refine ⟨by norm_num, one_pos, fun s hs hs1 => ⟨(1 - s) • x₀, ?_, fun x hx => ?_⟩⟩
  · rw [dist_eq_norm, show (1 - s) • x₀ - x₀ = (-s) • x₀ by
      rw [sub_smul, one_smul, neg_smul]; abel, norm_smul, hx₀, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos hs]
  · rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    have hz : ‖(1 - s) • x₀‖ = 1 - s := by
      rw [norm_smul, hx₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc ‖x‖ = ‖(x - (1 - s) • x₀) + (1 - s) • x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - (1 - s) • x₀‖ + ‖(1 - s) • x₀‖ := norm_add_le _ _
      _ < 1 := by rw [hz]; linarith

/-! ### Blow-up and boundedness of the singular energy -/

/-- Lebesgue volume of the unit ball of `ℝ³`. -/
def unitBallVol : ℝ := (volume (ball (0 : R3) 1)).toReal

theorem unitBallVol_pos : 0 < unitBallVol :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem volume_ball_R3 (z : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball z r) = ENNReal.ofReal (r ^ 3) * ENNReal.ofReal unitBallVol := by
  rw [Measure.addHaar_ball volume z hr, finrank_euclideanSpace, Fintype.card_fin, unitBallVol,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- The explicit blow-up constant `|B₁| κ³ / (16π² (2 + κ)⁴)`. -/
def blowConst (κ : ℝ) : ℝ := unitBallVol * κ ^ 3 / (16 * π ^ 2 * (2 + κ) ^ 4)

theorem blowConst_pos {κ : ℝ} (hκ : 0 < κ) : 0 < blowConst κ := by
  have := unitBallVol_pos
  unfold blowConst; positivity

/-- **Singular-energy blow-up at a corkscrew point:** for a pole `y` at distance `t ≤ r₀` from
`x₀`, `∫_D |∇Φ(x - y)|² dx ≥ blowConst κ / t`. -/
theorem singKernel_lintegral_lower {D : Set R3} {x₀ y : R3} {κ r₀ : ℝ}
    (hD : IsCorkscrewAt D x₀ κ r₀) (ht : 0 < dist y x₀) (htr : dist y x₀ ≤ r₀) :
    ENNReal.ofReal (blowConst κ / dist y x₀) ≤ ∫⁻ x in D, ENNReal.ofReal (singKernel y x) := by
  set t := dist y x₀ with ht_def
  obtain ⟨hκ, -, hc⟩ := hD
  obtain ⟨z, hz, hball⟩ := hc t ht htr
  set a : ℝ := 1 / (16 * π ^ 2 * ((2 + κ) * t) ^ 4) with ha
  have hne : ∀ᵐ x ∂(volume : Measure R3), x ≠ y := by
    rw [ae_iff]; simp
  have hpt : ∀ᵐ x ∂(volume.restrict (ball z (κ * t))),
      ENNReal.ofReal a ≤ ENNReal.ofReal (singKernel y x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with x hx hxy
    apply ENNReal.ofReal_le_ofReal
    rw [mem_ball] at hx
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hle : ‖x - y‖ ≤ (2 + κ) * t := by
      rw [← dist_eq_norm]
      have := dist_triangle4 x z x₀ y
      rw [dist_comm x₀ y] at this
      nlinarith
    unfold singKernel
    rw [ha]
    apply one_div_le_one_div_of_le (by positivity)
    have : ‖x - y‖ ^ 4 ≤ ((2 + κ) * t) ^ 4 := pow_le_pow_left₀ hpos.le hle 4
    nlinarith [sq_nonneg π, Real.pi_pos]
  calc ENNReal.ofReal (blowConst κ / t)
      = ENNReal.ofReal a * volume (ball z (κ * t)) := by
        rw [volume_ball_R3 z (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by rw [ha]; positivity)]
        congr 1
        rw [ha, blowConst]
        field_simp
    _ = ∫⁻ _ in ball z (κ * t), ENNReal.ofReal a := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in ball z (κ * t), ENNReal.ofReal (singKernel y x) := lintegral_mono_ae hpt
    _ ≤ ∫⁻ x in D, ENNReal.ofReal (singKernel y x) := lintegral_mono_set hball

/-- **Boundedness away from the pole:** if `D` stays at distance `2δ` from `x₀` and the pole
`y` is within `δ` of `x₀`, then `∫_D |∇Φ(x - y)|² ≤ |D| / (16π² δ⁴)`. -/
theorem singKernel_lintegral_upper {D : Set R3} {x₀ y : R3} {δ : ℝ} (hδ : 0 < δ)
    (hDm : MeasurableSet D) (hfar : ∀ x ∈ D, 2 * δ ≤ dist x x₀) (hy : dist y x₀ < δ) :
    ∫⁻ x in D, ENNReal.ofReal (singKernel y x) ≤
      ENNReal.ofReal (1 / (16 * π ^ 2 * δ ^ 4)) * volume D := by
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hDm fun x hx => ENNReal.ofReal_le_ofReal ?_
  have hd : δ ≤ ‖x - y‖ := by
    rw [← dist_eq_norm]
    linarith [hfar x hx, dist_triangle x y x₀]
  unfold singKernel
  apply one_div_le_one_div_of_le (by positivity)
  have : δ ^ 4 ≤ ‖x - y‖ ^ 4 := pow_le_pow_left₀ hδ.le hd 4
  nlinarith [sq_nonneg π, Real.pi_pos]

/-! ### The contradiction step -/

/-- **Isakov's exclusion step.** Let `A = D₁ ∩ B(x₀, r) ⊆ Ω` be corkscrew at `x₀`, and let poles
`y ∈ P` accumulate at `x₀`. Suppose that for each pole the weight `w_y` (in Isakov's argument
`(γ₁ - γ₂) ∇G₁(·, y) · ∇G₂(·, y)`) is integrable on `Ω` with `∫_Ω w_y = 0`, dominates
`c |∇Φ(· - y)|²` on `A` up to a fixed sign `σ = ±1` (the sign of the jump near `x₀`), and has
`L¹` mass at most `M` on `Ω \ A`. Then this is impossible. -/
theorem isakov_pointwise_exclusion {Ω D₁ P : Set R3} {x₀ : R3} {κ r₀ r c M σ : ℝ}
    (hD₁ : MeasurableSet D₁) (hsub : D₁ ∩ ball x₀ r ⊆ Ω)
    (hcork : IsCorkscrewAt (D₁ ∩ ball x₀ r) x₀ κ r₀) (hr : 0 < r) (hc : 0 < c)
    (hσ : σ = 1 ∨ σ = -1)
    (hacc : ∀ ε > 0, ∃ y ∈ P, 0 < dist y x₀ ∧ dist y x₀ < ε)
    (w : R3 → R3 → ℝ) (hint : ∀ y ∈ P, IntegrableOn (w y) Ω)
    (hid : ∀ y ∈ P, ∫ x in Ω, w y x = 0)
    (hloc : ∀ y ∈ P, dist y x₀ < r → ∀ x ∈ D₁ ∩ ball x₀ r, c * singKernel y x ≤ σ * w y x)
    (hfar : ∀ y ∈ P, dist y x₀ < r → ∫ x in Ω \ (D₁ ∩ ball x₀ r), |w y x| ≤ M) : False := by
  set A := D₁ ∩ ball x₀ r with hA
  have hAm : MeasurableSet A := hD₁.inter measurableSet_ball
  have hB := blowConst_pos hcork.1
  have hε : 0 < min (min r r₀) (c * blowConst κ / (|M| + 1)) :=
    lt_min (lt_min hr hcork.2.1) (by positivity)
  obtain ⟨y, hyP, ht, htε⟩ := hacc _ hε
  set t := dist y x₀
  have htr : t < r := htε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htr₀ : t ≤ r₀ := (htε.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have htB : t < c * blowConst κ / (|M| + 1) := htε.trans_le (min_le_right _ _)
  have hσw : IntegrableOn (fun x => σ * w y x) Ω := (hint y hyP).const_mul σ
  -- split `∫_Ω σ w = ∫_A σ w + ∫_{Ω \ A} σ w`
  have hsplit : ∫ x in Ω, σ * w y x = (∫ x in A, σ * w y x) + ∫ x in Ω \ A, σ * w y x := by
    rw [← integral_inter_add_sdiff hAm hσw, inter_eq_right.mpr hsub]
  have hzero : ∫ x in Ω, σ * w y x = 0 := by rw [integral_const_mul, hid y hyP, mul_zero]
  -- the far part is at least `-M`
  have hfarb : -M ≤ ∫ x in Ω \ A, σ * w y x := by
    have h1 := abs_integral_le_integral_abs (μ := volume.restrict (Ω \ A))
      (f := fun x => σ * w y x)
    have h2 : (fun x => |σ * w y x|) = fun x => |w y x| := by
      funext x; rcases hσ with rfl | rfl <;> simp
    rw [h2] at h1
    have := hfar y hyP htr
    linarith [neg_abs_le (∫ x in Ω \ A, σ * w y x)]
  -- the near part blows up
  have hAint : IntegrableOn (fun x => σ * w y x) A := hσw.mono_set hsub
  have hnn : 0 ≤ᵐ[volume.restrict A] fun x => σ * w y x := by
    filter_upwards [ae_restrict_mem hAm] with x hx
    exact (mul_nonneg hc.le (singKernel_nonneg y x)).trans (hloc y hyP htr x hx)
  have hnear : c * (blowConst κ / t) ≤ ∫ x in A, σ * w y x := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hAint.aestronglyMeasurable]
    have hfin : ∫⁻ x in A, ENNReal.ofReal (σ * w y x) ≠ ⊤ := hAint.lintegral_lt_top.ne
    have hle : ENNReal.ofReal (c * (blowConst κ / t)) ≤ ∫⁻ x in A, ENNReal.ofReal (σ * w y x) := by
      calc ENNReal.ofReal (c * (blowConst κ / t))
          = ENNReal.ofReal c * ENNReal.ofReal (blowConst κ / t) := ENNReal.ofReal_mul hc.le
        _ ≤ ENNReal.ofReal c * ∫⁻ x in A, ENNReal.ofReal (singKernel y x) :=
            by gcongr; exact singKernel_lintegral_lower hcork ht htr₀
        _ = ∫⁻ x in A, ENNReal.ofReal c * ENNReal.ofReal (singKernel y x) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ = ∫⁻ x in A, ENNReal.ofReal (c * singKernel y x) := by
            congr 1; funext x; rw [ENNReal.ofReal_mul hc.le]
        _ ≤ ∫⁻ x in A, ENNReal.ofReal (σ * w y x) := by
            refine setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal ?_
            exact hloc y hyP htr x hx
    have := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  -- combine: `c B / t ≤ M < |M| + 1 < c B / t`
  have hM : c * (blowConst κ / t) ≤ M := by linarith
  have hbig : |M| + 1 < c * (blowConst κ / t) := by
    rw [← mul_div_assoc, lt_div_iff₀ ht]
    rw [lt_div_iff₀ (by positivity)] at htB
    linarith
  linarith [le_abs_self M]

/-! ### Packaged form -/

/-- The singular-solution data Isakov's argument supplies at a boundary point `x₀ ∈ ∂D₁ \ D̄₂`:
poles accumulating at `x₀`, an integrable weight with vanishing Alessandrini integral, local
domination of the Newtonian energy on `D₁ ∩ B(x₀, r)` with the sign `σ` of the jump, and a
uniform `L¹` bound elsewhere. Constructing it from equal DtN maps is the open part of AH86. -/
structure IsakovSingularData (Ω D₁ : Set R3) (x₀ : R3) where
  P : Set R3
  w : R3 → R3 → ℝ
  r : ℝ
  c : ℝ
  M : ℝ
  σ : ℝ
  hr : 0 < r
  hc : 0 < c
  hσ : σ = 1 ∨ σ = -1
  hacc : ∀ ε > 0, ∃ y ∈ P, 0 < dist y x₀ ∧ dist y x₀ < ε
  hint : ∀ y ∈ P, IntegrableOn (w y) Ω
  hid : ∀ y ∈ P, ∫ x in Ω, w y x = 0
  hloc : ∀ y ∈ P, dist y x₀ < r → ∀ x ∈ D₁ ∩ ball x₀ r, c * singKernel y x ≤ σ * w y x
  hfar : ∀ y ∈ P, dist y x₀ < r → ∫ x in Ω \ (D₁ ∩ ball x₀ r), |w y x| ≤ M

/-- No boundary point of a corkscrew inclusion inside `Ω` carries Isakov singular data. -/
theorem IsakovSingularData.false {Ω D₁ : Set R3} {x₀ : R3} {κ r₀ : ℝ}
    (hD₁ : MeasurableSet D₁) (hD₁Ω : D₁ ⊆ Ω) (hcork : IsCorkscrewAt D₁ x₀ κ r₀) (hκ : κ ≤ 1)
    (S : IsakovSingularData Ω D₁ x₀) : False :=
  isakov_pointwise_exclusion hD₁ (inter_subset_left.trans hD₁Ω) (hcork.inter_ball hκ S.hr)
    S.hr S.hc S.hσ S.hacc S.w S.hint S.hid S.hloc S.hfar

/-- **Control (the data is not contradictory on its own):** at a point `x₀` at positive distance
`r` from `D₁`, the zero weight with every pole allowed is valid `IsakovSingularData`. So the
contradiction in `IsakovSingularData.false` comes from the corkscrew blow-up at `x₀`, not from
the other fields. -/
def isakovSingularData_of_far {Ω D₁ : Set R3} {x₀ : R3} {r : ℝ} (hr : 0 < r)
    (hfar : D₁ ∩ ball x₀ r = ∅) : IsakovSingularData Ω D₁ x₀ where
  P := univ
  w := fun _ _ => 0
  r := r
  c := 1
  M := 0
  σ := 1
  hr := hr
  hc := one_pos
  hσ := Or.inl rfl
  hacc := fun ε hε => by
    obtain ⟨v, hv⟩ : ∃ v : R3, ‖v‖ = ε / 2 := exists_norm_eq R3 (by positivity)
    refine ⟨x₀ + v, mem_univ _, ?_, ?_⟩ <;>
      rw [dist_eq_norm, add_sub_cancel_left, hv] <;> linarith
  hint := fun _ _ => integrableOn_zero
  hid := fun _ _ => by simp
  hloc := fun _ _ _ x hx => by rw [hfar] at hx; exact absurd hx (notMem_empty x)
  hfar := fun _ _ _ => by simp

/-- **Isakov's boundary inclusion (packaged):** if `D₁ ⊆ Ω` is corkscrew (aperture `≤ 1`) at every
point of its frontier, and every frontier point outside `D̄₂` carries Isakov singular data,
then `∂D₁ ⊆ D̄₂`. -/
theorem isakov_frontier_subset_closure {Ω D₁ D₂ : Set R3}
    (hD₁ : MeasurableSet D₁) (hD₁Ω : D₁ ⊆ Ω)
    (hcork : ∀ x₀ ∈ frontier D₁, ∃ κ r₀, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hdata : ∀ x₀ ∈ frontier D₁, x₀ ∉ closure D₂ → Nonempty (IsakovSingularData Ω D₁ x₀)) :
    frontier D₁ ⊆ closure D₂ := by
  intro x₀ hx₀
  by_contra hx
  obtain ⟨κ, r₀, hκ, hc⟩ := hcork x₀ hx₀
  obtain ⟨S⟩ := hdata x₀ hx₀ hx
  exact S.false hD₁ hD₁Ω hc hκ

/-- **Witness:** for the unit ball every frontier point is corkscrew with aperture `1/2`. -/
theorem ball_frontier_corkscrew :
    ∀ x₀ ∈ frontier (ball (0 : R3) 1), ∃ κ r₀, κ ≤ 1 ∧ IsCorkscrewAt (ball (0 : R3) 1) x₀ κ r₀ := by
  intro x₀ hx₀
  rw [frontier_ball (0 : R3) one_ne_zero, mem_sphere_zero_iff_norm] at hx₀
  exact ⟨1 / 2, 1, by norm_num, isCorkscrewAt_ball hx₀⟩

end MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D
