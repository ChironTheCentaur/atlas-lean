/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellChordWindowBand3D
public import MathlibExt.Analysis.Scattering.LaunchStayPositive3D

/-!
# Launch slopes and the exits of the chord window (tensor rigidity, N2 family half)

`ShellChordWindowBand3D.exit_of_sphereForm_slope` turns a relative launch slope
`η ≥ |⟪γ 0, γ′ 0⟫| / ‖γ′ 0‖` into a forward exit through the sphere `‖γ‖ = R₁`. Here:

* `exits_of_slope`: the same slope bound gives BOTH exits, forward and for `t ↦ γ (-t)`, in the
  form of the fields `hexf`, `hexb` of `GlobalTensorRigidity3D.WindowAt` when `R₁² = R² + x/2`.
* `slopeCollarδ`, `slopeCollarδ_pos`, `slope_conds_of_le`: the collar-thinness condition.
  A slope bound `η ≤ K √h` at height `h` meets both launch conditions of
  `exit_of_sphereForm_slope` once `0 ≤ h ≤ slopeCollarδ τlo ρ κ C₁ s K`, with
  `slopeCollarδ = min (s² κ / (2 (C₁+1) K²)) ((ρ² - τlo²) κ s² / (8 K²))`; `ρ ≤ ‖γ 0‖`.
* `slope_of_cut`: the ζ cut gives the slope, in a frame where the radial part of the launch
  velocity is `O(h² λ)` up to an `O(h²)` cross term and the velocity has size `≥ c_t h` (the
  scattering frame `(h² ∂_h, h ∂_y)`, constants of review REVIEW_1774_N2 E1/E2):
  `W′ ≠ 0 ⇒ |⟪z, v⟫| ≤ (a √(3κ) √h + b h) / c_t · ‖v‖`.
* `windowExits_of_cut`: the three together, the family statement for one launch.
* `standardFrame_slope_control`: **control, and a limit of the above.** In the STANDARD frame
  (`ShellGlobalChart3D.shellChart`, frame `e i`, so `γ′ 0 = (λ, cos θ, sin θ)` under
  `LocalInjectivity3D.Launch`) the cut constrains nothing radial: at `z = (0, r, 0)`, `λ = θ = 0`
  the cut weight is the full Gaussian at every height and the slope is `r`. So on that chart
  `slope_of_cut`'s radial hypothesis fails and the exits cannot come from the cut.

The two κ's are kept apart: `κz` is the bend in the cut, `κs` the sphere convexity in the window.

Route and status: thread "Prove exit slopes for tensor rigidity",
`herglotz-d1/t3-scat-4f/kernel2box/k2b5/win3/STATUS_N2.md`. No novelty is claimed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace MathlibExt.Analysis.Scattering.ShellLaunchSlope3D

open MathlibExt.Analysis.Scattering.ShellChordWindowBand3D (exit_of_sphereForm_slope)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeightCut ownBendWeight)
open MathlibExt.Analysis.Scattering.LaunchStayPositive3D (shallow_of_ownBendWeightCut_ne_zero)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Both exits from one slope bound -/

/-- **Both exits from a relative slope bound.** The hypotheses of `exit_of_sphereForm_slope` on
`γ` give the forward exit, and (sphere form, speed floor and slope being invariant under
`t ↦ -t`) the backward one: both in the form of `WindowAt.hexf` / `WindowAt.hexb`. -/
theorem exits_of_slope {γ γ' γ'' : ℝ → E3} {τlo R₁ κ C₁ s η : ℝ} (hτ : 0 ≤ τlo)
    (hR₁ : 0 < R₁) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hs : 0 < s) (hv : γ' 0 ≠ 0)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κ * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → s * ‖γ' 0‖ ≤ ‖γ' t‖)
    (h0 : ‖γ 0‖ < R₁) (hslope : |inner ℝ (γ 0) (γ' 0)| ≤ η * ‖γ' 0‖)
    (hη : η ≤ s * √(κ / (2 * (C₁ + 1))))
    (hlev : τlo ^ 2 + 4 * η ^ 2 / (κ * s ^ 2) < ‖γ 0‖ ^ 2) :
    (∃ t, 0 ≤ t ∧ R₁ ^ 2 ≤ ‖γ t‖ ^ 2) ∧ ∃ t, 0 ≤ t ∧ R₁ ^ 2 ≤ ‖γ (-t)‖ ^ 2 := by
  constructor
  · obtain ⟨T, hT, hTR, -, -⟩ := exit_of_sphereForm_slope hτ hR₁ hκ hC₁ hs hv hγ hγ' hform
      hspeed h0 hslope hη hlev
    exact ⟨T, hT.le, by rw [hTR]⟩
  · have hb : ∀ t, HasDerivAt (fun t => γ (-t)) (-γ' (-t)) t := fun t => by
      simpa [Function.comp_def] using (hγ (-t)).scomp t (hasDerivAt_neg t)
    have hb' : ∀ t, HasDerivAt (fun t => -γ' (-t)) (γ'' (-t)) t := fun t => by
      have := ((hγ' (-t)).scomp t (hasDerivAt_neg t)).neg
      simp only [Function.comp_def, neg_one_smul, neg_neg] at this
      exact this
    obtain ⟨T, hT, hTR, -, -⟩ := exit_of_sphereForm_slope (γ := fun t => γ (-t))
      (γ' := fun t => -γ' (-t)) (γ'' := fun t => γ'' (-t)) hτ hR₁ hκ hC₁ hs
      (by simpa using hv) hb hb'
      (fun t h1 h2 => by simpa [norm_neg, inner_neg_right, neg_sq] using hform (-t) h1 h2)
      (fun t h1 h2 => by simpa using hspeed (-t) h1 h2) (by simpa using h0)
      (by simpa [inner_neg_right, abs_neg] using hslope) hη (by simpa using hlev)
    exact ⟨T, hT.le, by rw [show ‖γ (-T)‖ = R₁ from hTR]⟩

/-! ## The collar-thinness condition -/

/-- **The collar thinness** for a slope bound `η ≤ K √h` at height `h`: sphere convexity `κ`,
sphere-form constant `C₁`, speed floor `s`, convex shell from `τlo`, launch radius `≥ ρ`. -/
def slopeCollarδ (τlo ρ κ C₁ s K : ℝ) : ℝ :=
  min (s ^ 2 * κ / (2 * (C₁ + 1) * K ^ 2)) ((ρ ^ 2 - τlo ^ 2) * κ * s ^ 2 / (8 * K ^ 2))

theorem slopeCollarδ_pos {τlo ρ κ C₁ s K : ℝ} (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hs : 0 < s)
    (hK : 0 < K) (hρ : τlo ^ 2 < ρ ^ 2) : 0 < slopeCollarδ τlo ρ κ C₁ s K := by
  have : 0 < ρ ^ 2 - τlo ^ 2 := by linarith
  unfold slopeCollarδ
  exact lt_min (by positivity) (by positivity)

/-- **Thin collar ⇒ both launch conditions** of `exit_of_sphereForm_slope` for `η = K √h`. -/
theorem slope_conds_of_le {τlo ρ κ C₁ s K h N : ℝ} (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hs : 0 < s)
    (hK : 0 < K) (hρ : τlo ^ 2 < ρ ^ 2) (hρN : ρ ^ 2 ≤ N) (hh : 0 ≤ h)
    (hhδ : h ≤ slopeCollarδ τlo ρ κ C₁ s K) :
    K * √h ≤ s * √(κ / (2 * (C₁ + 1))) ∧ τlo ^ 2 + 4 * (K * √h) ^ 2 / (κ * s ^ 2) < N := by
  have hh1 : h ≤ s ^ 2 * κ / (2 * (C₁ + 1) * K ^ 2) := hhδ.trans (min_le_left _ _)
  have hh2 : h ≤ (ρ ^ 2 - τlo ^ 2) * κ * s ^ 2 / (8 * K ^ 2) := hhδ.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hh1 hh2
  constructor
  · rw [show K * √h = √(K ^ 2 * h) by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK.le],
      show s * √(κ / (2 * (C₁ + 1))) = √(s ^ 2 * (κ / (2 * (C₁ + 1)))) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]]
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc K ^ 2 * h * (2 * (C₁ + 1)) = h * (2 * (C₁ + 1) * K ^ 2) := by ring
      _ ≤ s ^ 2 * κ := hh1
  · rw [mul_pow, Real.sq_sqrt hh]
    have : 4 * (K ^ 2 * h) / (κ * s ^ 2) ≤ (ρ ^ 2 - τlo ^ 2) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-! ## The ζ cut gives the slope -/

/-- **The ζ cut gives the slope** (N2_ZETA_CUT step 2, with the factor `1/c_t` and the cross term
`b h²` of REVIEW_1774_N2 E1/E2). In a frame where the radial part of the launch velocity `v` at the
base point `z` is at most `a h² |λ| + b h²` and `‖v‖ ≥ c_t h` (height `h = x(z)`), a launch that
the cut weight keeps (`W′ ≠ 0`, so `h λ² < 3κ`) has relative slope `≤ (a √(3κ) √h + b h) / c_t`. -/
theorem slope_of_cut {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    {h κ lam a b ct : ℝ} {z v : E3} (hh : 0 < h) (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hct : 0 < ct) (hW : ownBendWeightCut F S χ ζ h κ lam ≠ 0)
    (hrad : |inner ℝ z v| ≤ a * h ^ 2 * |lam| + b * h ^ 2) (htan : ct * h ≤ ‖v‖) :
    |inner ℝ z v| ≤ (a * √(3 * κ) * √h + b * h) / ct * ‖v‖ := by
  have hsh : h * lam ^ 2 < 3 * κ := shallow_of_ownBendWeightCut_ne_zero hζ hκ hW
  -- `h |λ| ≤ √h √(3κ)`
  have hl : h * |lam| ≤ √h * √(3 * κ) := by
    rw [← Real.sqrt_mul hh.le, ← abs_of_pos hh, ← abs_mul]
    apply Real.abs_le_sqrt
    rw [abs_of_pos hh]
    nlinarith
  have hX : 0 ≤ a * √(3 * κ) * √h + b * h := by positivity
  calc |inner ℝ z v| ≤ a * h ^ 2 * |lam| + b * h ^ 2 := hrad
    _ = a * h * (h * |lam|) + b * h ^ 2 := by ring
    _ ≤ a * h * (√h * √(3 * κ)) + b * h ^ 2 := by gcongr
    _ = (a * √(3 * κ) * √h + b * h) / ct * (ct * h) := by field_simp
    _ ≤ (a * √(3 * κ) * √h + b * h) / ct * ‖v‖ := by gcongr

/-! ## The family statement for one launch -/

/-- **The exits of one launch from the ζ cut, for a thin collar.** At a launch with base point
`γ 0`, launch velocity `γ′ 0`, height `h = x(γ 0) ∈ (0, 1]` and bend `κz ∈ (0, κmax]`:
if the cut weight keeps it and the frame has the scattering radial row (`hrad`, `htan`), then
with `K = (a √(3 κmax) + b) / c_t` and the collar thin, `h ≤ slopeCollarδ τlo ρ κs C₁ s K`, both
exits through `‖γ‖² = R² + x/2` exist (`R₁² = R² + x/2`), in the form of `WindowAt.hexf/hexb`. -/
theorem windowExits_of_cut {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    {γ γ' γ'' : ℝ → E3} {R x τlo R₁ κs C₁ s ρ h κz κmax lam a b ct : ℝ}
    (hτ : 0 ≤ τlo) (hR₁ : 0 < R₁) (hR₁x : R₁ ^ 2 = R ^ 2 + x / 2) (hκs : 0 < κs)
    (hC₁ : 0 ≤ C₁) (hs : 0 < s) (hv : γ' 0 ≠ 0)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κs * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → s * ‖γ' 0‖ ≤ ‖γ' t‖)
    (h0 : ‖γ 0‖ < R₁) (hρ : τlo ^ 2 < ρ ^ 2) (hρpos : 0 ≤ ρ) (hρ0 : ρ ≤ ‖γ 0‖)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκz : 0 < κz) (hκmax : κz ≤ κmax)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hct : 0 < ct) (hab : 0 < a * √(3 * κmax) + b)
    (hW : ownBendWeightCut F S χ ζ h κz lam ≠ 0)
    (hrad : |inner ℝ (γ 0) (γ' 0)| ≤ a * h ^ 2 * |lam| + b * h ^ 2) (htan : ct * h ≤ ‖γ' 0‖)
    (hthin : h ≤ slopeCollarδ τlo ρ κs C₁ s ((a * √(3 * κmax) + b) / ct)) :
    (∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖γ t‖ ^ 2) ∧ ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖γ (-t)‖ ^ 2 := by
  set K := (a * √(3 * κmax) + b) / ct with hKdef
  have hK : 0 < K := div_pos hab hct
  have hρN : ρ ^ 2 ≤ ‖γ 0‖ ^ 2 := by gcongr
  obtain ⟨hη, hlev⟩ := slope_conds_of_le hκs hC₁ hs hK hρ hρN hh.le hthin
  -- the slope `η = K √h`
  have hsl := slope_of_cut hζ hh hκz ha hb hct hW hrad htan
  have hηK : (a * √(3 * κz) * √h + b * h) / ct ≤ K * √h := by
    rw [hKdef, div_mul_eq_mul_div]
    gcongr
    have h1 : √(3 * κz) ≤ √(3 * κmax) := Real.sqrt_le_sqrt (by linarith)
    have h2 : h ≤ √h := by
      have := Real.abs_le_sqrt (x := h) (y := h) (by nlinarith)
      rwa [abs_of_pos hh] at this
    have h3 : 0 ≤ √h := Real.sqrt_nonneg h
    nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_le_mul_of_nonneg_left h1 ha]
  have hslope : |inner ℝ (γ 0) (γ' 0)| ≤ K * √h * ‖γ' 0‖ :=
    hsl.trans (mul_le_mul_of_nonneg_right hηK (norm_nonneg _))
  rw [← hR₁x]
  exact exits_of_slope hτ hR₁ hκs hC₁ hs hv hγ hγ' hform hspeed h0 hslope hη hlev

/-! ## A first-order cross term (cap charts against the `|z|` spheres) -/

/-- **The ζ cut with a first-order cross term.** On a polar cap the radial row of the launch
velocity against the `|z|` spheres has a cross term `b h` (`b ≍ d r ρ |y|`), not `b h²`: then
the cut gives the relative slope `(a √(3κ) √h + b) / c_t`, which stays `≥ b / c_t` as `h → 0`. -/
theorem slope_of_cut₁ {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    {h κ lam a b ct : ℝ} {z v : E3} (hh : 0 < h) (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hct : 0 < ct) (hW : ownBendWeightCut F S χ ζ h κ lam ≠ 0)
    (hrad : |inner ℝ z v| ≤ a * h ^ 2 * |lam| + b * h) (htan : ct * h ≤ ‖v‖) :
    |inner ℝ z v| ≤ (a * √(3 * κ) * √h + b) / ct * ‖v‖ := by
  have hsh : h * lam ^ 2 < 3 * κ := shallow_of_ownBendWeightCut_ne_zero hζ hκ hW
  have hl : h * |lam| ≤ √h * √(3 * κ) := by
    rw [← Real.sqrt_mul hh.le, ← abs_of_pos hh, ← abs_mul]
    apply Real.abs_le_sqrt
    rw [abs_of_pos hh]
    nlinarith
  have hX : 0 ≤ a * √(3 * κ) * √h + b := by positivity
  calc |inner ℝ z v| ≤ a * h ^ 2 * |lam| + b * h := hrad
    _ = h * (a * (h * |lam|) + b) := by ring
    _ ≤ h * (a * (√h * √(3 * κ)) + b) := by gcongr
    _ = (a * √(3 * κ) * √h + b) / ct * (ct * h) := by field_simp
    _ ≤ (a * √(3 * κ) * √h + b) / ct * ‖v‖ := by gcongr

/-- **The collar thinness with a fixed slope part.** If the fixed part `B` of the slope is below
the window `M`, then `A √h + B ≤ M` for `0 ≤ h ≤ ((M - B) / A)²`. -/
theorem sqrt_slope_le_of_le {A B M h : ℝ} (hA : 0 < A) (hBM : B ≤ M) (_hh : 0 ≤ h)
    (hδ : h ≤ ((M - B) / A) ^ 2) : A * √h + B ≤ M := by
  have h1 : √h ≤ (M - B) / A := by
    calc √h ≤ √(((M - B) / A) ^ 2) := Real.sqrt_le_sqrt hδ
      _ = (M - B) / A := Real.sqrt_sq (div_nonneg (by linarith) hA.le)
  have : A * √h ≤ M - B := by
    calc A * √h ≤ A * ((M - B) / A) := by gcongr
      _ = M - B := by field_simp
  linarith

/-- **The exits of one launch with a first-order cross term** (the cap form): if the cut keeps
the launch, `|⟪γ 0, γ′ 0⟫| ≤ a h² |λ| + b h`, `‖γ′ 0‖ ≥ c_t h`, the fixed part `b / c_t` is below
the window `M = s √(κs / (2(C₁+1)))`, the collar is thin (`h ≤ ((M - b/c_t) c_t / (a √(3κmax)))²`)
and the launch radius clears the dip at the full window (`τlo² + 4 M² / (κs s²) < ‖γ 0‖²`), then
both exits through `‖γ‖² = R² + x/2` exist. -/
theorem windowExits_of_cut₁ {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    {γ γ' γ'' : ℝ → E3} {R x τlo R₁ κs C₁ s h κz κmax lam a b ct : ℝ}
    (hτ : 0 ≤ τlo) (hR₁ : 0 < R₁) (hR₁x : R₁ ^ 2 = R ^ 2 + x / 2) (hκs : 0 < κs)
    (hC₁ : 0 ≤ C₁) (hs : 0 < s) (hv : γ' 0 ≠ 0)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κs * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → s * ‖γ' 0‖ ≤ ‖γ' t‖)
    (h0 : ‖γ 0‖ < R₁) (hh : 0 < h) (hκz : 0 < κz) (hκmax : κz ≤ κmax)
    (ha : 0 < a) (hb : 0 ≤ b) (hct : 0 < ct)
    (hW : ownBendWeightCut F S χ ζ h κz lam ≠ 0)
    (hrad : |inner ℝ (γ 0) (γ' 0)| ≤ a * h ^ 2 * |lam| + b * h) (htan : ct * h ≤ ‖γ' 0‖)
    (hfix : b / ct ≤ s * √(κs / (2 * (C₁ + 1))))
    (hthin : h ≤ ((s * √(κs / (2 * (C₁ + 1))) - b / ct) / (a * √(3 * κmax) / ct)) ^ 2)
    (hlev : τlo ^ 2 + 4 * (s * √(κs / (2 * (C₁ + 1)))) ^ 2 / (κs * s ^ 2) < ‖γ 0‖ ^ 2) :
    (∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖γ t‖ ^ 2) ∧ ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖γ (-t)‖ ^ 2 := by
  set M := s * √(κs / (2 * (C₁ + 1))) with hM
  have hA : 0 < a * √(3 * κmax) / ct := by
    have : 0 < √(3 * κmax) := Real.sqrt_pos.2 (by linarith)
    positivity
  have hsl := slope_of_cut₁ hζ hh hκz ha.le hb hct hW hrad htan
  have hηM : (a * √(3 * κz) * √h + b) / ct ≤ M := by
    have h1 : √(3 * κz) ≤ √(3 * κmax) := Real.sqrt_le_sqrt (by linarith)
    have h2 := sqrt_slope_le_of_le hA hfix hh.le hthin
    calc (a * √(3 * κz) * √h + b) / ct ≤ (a * √(3 * κmax) * √h + b) / ct := by gcongr
      _ = a * √(3 * κmax) / ct * √h + b / ct := by ring
      _ ≤ M := h2
  have hη0 : 0 ≤ (a * √(3 * κz) * √h + b) / ct := by positivity
  rw [← hR₁x]
  refine exits_of_slope hτ hR₁ hκs hC₁ hs hv hγ hγ' hform hspeed h0 hsl hηM ?_
  calc τlo ^ 2 + 4 * ((a * √(3 * κz) * √h + b) / ct) ^ 2 / (κs * s ^ 2)
      ≤ τlo ^ 2 + 4 * M ^ 2 / (κs * s ^ 2) := by gcongr
    _ < ‖γ 0‖ ^ 2 := hlev

/-! ## Control: the standard frame gives no slope bound -/

/-- **Control (the standard frame).** On a chart whose frame is the standard basis
(`ShellGlobalChart3D.shellChart`), a launch at `z = (0, r, 0)` with `λ = 0`, `θ = 0` has velocity
`(0, cos 0, sin 0) = (0, 1, 0)`: the cut weight there is the uncut Gaussian at every height `h`
(`ζ 0 = 1`), yet the relative slope is `r`, so no bound `η ≤ K √h` holds once `K √h < r`.
The backward curve is then an inward radial launch, whose exit needs non-trapping (W2), not the
cut. -/
theorem standardFrame_slope_control {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ0 : ζ 0 = 1) {r h κ K : ℝ}
    (hr : 0 < r) (hKh : K * √h < r) :
    ownBendWeightCut F S χ ζ h κ 0 = ownBendWeight F S χ κ 0 ∧
      inner ℝ (WithLp.toLp 2 ![0, r, 0] : E3) (WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0]) = r ∧
      ‖(WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0] : E3)‖ = 1 ∧
      ¬ |inner ℝ (WithLp.toLp 2 ![0, r, 0] : E3) (WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0])| ≤
        K * √h * ‖(WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0] : E3)‖ := by
  have hin : inner ℝ (WithLp.toLp 2 ![0, r, 0] : E3)
      (WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0]) = r := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hn : ‖(WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0] : E3)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine ⟨by simp [ownBendWeightCut, hζ0], hin, hn, ?_⟩
  rw [hin, hn, mul_one, abs_of_pos hr]
  exact not_le.2 hKh

end MathlibExt.Analysis.Scattering.ShellLaunchSlope3D
