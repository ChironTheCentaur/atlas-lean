/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellChordWindow3D
public import MathlibExt.Analysis.Scattering.CollarConvexity3D
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The lower band and the speed floor of the no-reentry window (tensor rigidity, K2B-5)

The exit lemma `ShellChordWindow3D.exit_of_sphereForm` takes two named inputs: the **lower band**
(the curve stays at radius `≥ τlo` until it reaches the sphere of radius `R₁`) and a **speed floor**
on the band. This file proves both.

## Main results

* `band_fwd` (real-variable core of the lower band): if `φ″ ≥ m > 0` wherever `lo ≤ φ ≤ hi` and
  `|φ′| ≤ δ`, and the launch has `φ′(0) ≥ -a` with `0 ≤ a ≤ δ` and `φ(0) > lo + a²/m`, then
  `φ ≥ lo` on every `[0, t]` on which `φ < hi`. The curve can only dip by `a²/m` before it turns
  around, and after its first minimum it only climbs.
* `sphere_conv`: the convex extension's band inequality and a speed floor `v₀` give the convexity
  input of `exit_fwd` for `φ = ‖γ‖²`, with `δ = 2√(κv₀²/(2(C₁+1)))`, `m = κv₀²`.
* `exit_of_sphereForm_launch`: `exit_of_sphereForm` with the lower band discharged by `band_fwd`
  from the launch alone: `2⟪γ 0, γ′ 0⟫ ≥ -a`, `a ≤ δ`, `τlo² + a²/(κv₀²) < ‖γ 0‖²`. The outward or
  tangent case `a = 0` is `exit_of_sphereForm_outward` (needs only `τlo < ‖γ 0‖`).
* `hasDerivAt_energy`, `energy_const`, `speed_floor`, `speed_floor_of_chr` (the speed floor):
  `E(t) = G(γ t)(γ′ t, γ′ t)` has `E′ = DG[γ′](γ′, γ′) + 2G(γ″, γ′)`, which is `0` for a
  `G`-geodesic (`γ″ = -Γ(γ′, γ′)` with the first-kind Christoffel identity
  `2G(Γ(v, v), v) = DG[v](v, v)`); with `c‖v‖² ≤ G(v, v) ≤ B‖v‖²` along the curve,
  `‖γ′ t‖ ≥ √(c/B) ‖γ′ 0‖`.
* Exit times as launch functions (`hitTime`, `measurable_hitTime`, `hitTime_lt_hitTime`,
  `deriv_nonneg_at_hitTime`): the first time `τ(p) ≥ 0` with `c ≤ f(p, t)`, for a jointly continuous
  `f`, is measurable (`{τ ≤ s}` is the projection of a closed set along the compact `[0, s]`).
  `shellEnds Φ R x p = (a′, a″, b″, b′)` are the backward and forward exits of `‖Φ(p, ·)‖²` from the
  levels `R² + x/2` and `R² + x/4` (`shellX = R² - ‖z‖² = -x/2, -x/4`), and
  `shellWindow Φ R x p t = windowFn a′ a″ b″ b′ t`; `measurable_shellWindow`, `shellEnds_order`
  (`a′ < a″ ≤ 0 ≤ b″ < b′` for a launch inside the level `R² + x/4`),
  `shellWindow_outside` (with `(‖γ‖²)″ ≥ 0` wherever `‖γ‖ > R`, e.g. Euclidean `G` there, the curve
  is outside the closed `R`-ball off `[a″, b″]`, via `CollarConvexity3D.outside_off_window`) and
  `shellWindow_mul_eq` (pointwise `ϑ_w F = F`), `exit_of_sphereForm_slope` (the launch inputs from
  a relative slope bound `η`),
  `shellEnds_width` (both transition widths `≥ x/(4V)` when `|(‖γ‖²)′| ≤ V`), and
  `shellWindow_chord` (the chord identity `∫ ϑ_w F = ∫_{[a′, b′]} F` for every `F` that vanishes
  outside the ball). The exits exist (`hexf`, `hexb`) is the named input: W2
  (`exit_of_sphereForm_launch` with `R₁² = R² + x/2`) forward, and the same for `t ↦ Φ(p, -t)`.

Route: thread "Prove no-reentry window for tensor rigidity", status
`herglotz-d1/t3-scat-4f/kernel2box/k2b5/win3/STATUS_WIN3.md`. Credit: strictly convex foliations
are Stefanov–Uhlmann–Vasy's (arXiv:1410.5145); the barrier and energy arguments are classical.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace MathlibExt.Analysis.Scattering.ShellChordWindowBand3D

open MathlibExt.Analysis.Scattering.ShellChordWindow3D
open MathlibExt.Analysis.Scattering.CollarConvexity3D (outside_off_window)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The lower band -/

/-- **Lower band, real-variable core.** Under the convexity input of `exit_fwd`, a launch with
`φ′(0) ≥ -a` (`0 ≤ a ≤ δ`) and `φ(0) > lo + a²/m` keeps `φ ≥ lo` until `φ` reaches `hi`. -/
theorem band_fwd {φ φ' φ'' : ℝ → ℝ} {lo hi δ m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (haδ : a ≤ δ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hconv : ∀ t, lo ≤ φ t → φ t ≤ hi → |φ' t| ≤ δ → m ≤ φ'' t)
    (hd0 : -a ≤ φ' 0) (hlow : lo + a ^ 2 / m < φ 0) :
    ∀ t, 0 ≤ t → (∀ s, 0 ≤ s → s ≤ t → φ s < hi) → lo ≤ φ t := by
  intro t ht hlt
  by_contra hbad
  push Not at hbad
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt
  have hq : 0 ≤ a ^ 2 / m := by positivity
  have hlo0 : lo < φ 0 := by linarith
  -- the first time `τ ≤ t` at which `φ ≤ lo`
  set S := {u : ℝ | 0 ≤ u ∧ u ≤ t ∧ φ u ≤ lo}
  have hSc : IsClosed S := (isClosed_le continuous_const continuous_id).inter
    ((isClosed_le continuous_id continuous_const).inter (isClosed_le hcont continuous_const))
  have hSne : S.Nonempty := ⟨t, ht, le_rfl, hbad.le⟩
  have hSb : BddBelow S := ⟨0, fun u hu => hu.1⟩
  set τ := sInf S
  have hτ : τ ∈ S := hSc.csInf_mem hSne hSb
  have hτeq : φ τ = lo := by
    obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' hτ.1 hcont.continuousOn ⟨hτ.2.2, hlo0.le⟩
    have : τ ≤ s := csInf_le hSb ⟨hs.1, hs.2.trans hτ.2.1, hseq.le⟩
    rw [le_antisymm hs.2 this] at hseq
    exact hseq
  -- on `[0, τ]` the curve is in the band
  have hbandτ : ∀ s, 0 ≤ s → s ≤ τ → lo ≤ φ s ∧ φ s ≤ hi := by
    intro s hs hsτ
    refine ⟨?_, (hlt s hs (hsτ.trans hτ.2.1)).le⟩
    rcases hsτ.lt_or_eq with h | h
    · by_contra hc
      push Not at hc
      exact absurd (csInf_le hSb ⟨hs, h.le.trans hτ.2.1, hc.le⟩) (not_le.2 h)
    · rw [h, hτeq]
  have hpos : ∀ c, |c| ≤ δ → ∀ s, 0 ≤ s → s ≤ τ → φ' s = c → 0 < φ'' s := by
    intro c hc s hs hsτ he
    have := hconv s (hbandτ s hs hsτ).1 (hbandτ s hs hsτ).2 (by rw [he]; exact hc)
    linarith
  have haδ' : |-a| ≤ δ := by rw [abs_neg, abs_of_nonneg ha]; exact haδ
  have h0δ : |(0 : ℝ)| ≤ δ := by rw [abs_zero]; exact ha.trans haδ
  -- `φ′ ≥ -a` on `[0, τ]`
  have hfa : ∀ s, 0 ≤ s → s ≤ τ → -a ≤ φ' s := fun s hs hsτ =>
    deriv_barrier hφ' (fun u hu1 hu2 he => hpos (-a) haδ' u hu1 (hu2.trans hsτ) he) hd0 hs
  set s₀ := a / m
  have hs₀ : 0 ≤ s₀ := div_nonneg ha hm.le
  -- before `s₀ = a/m` the curve loses at most `a · s₀ = a²/m`
  have hph1 : ∀ s, 0 ≤ s → s ≤ τ → s ≤ s₀ → φ 0 - a ^ 2 / m ≤ φ s := by
    intro s hs hsτ hss
    have h1 := lin_lower (t₀ := 0) hφ (fun u hu1 hu2 => hfa u hu1 (hu2.trans hsτ)) hs
    have h2 : a * s ≤ a ^ 2 / m := by
      calc a * s ≤ a * s₀ := mul_le_mul_of_nonneg_left hss ha
        _ = a ^ 2 / m := by simp only [s₀]; ring
    linarith
  rcases le_total τ s₀ with hτs | hτs
  · have := hph1 τ hτ.1 le_rfl hτs
    linarith
  · -- by `s₀` the derivative has turned non-negative
    have hd : 0 ≤ φ' s₀ := by
      by_cases hA : ∃ u, 0 ≤ u ∧ u ≤ s₀ ∧ 0 ≤ φ' u
      · obtain ⟨u, hu0, hus, hu⟩ := hA
        exact deriv_barrier hφ' (fun w hw1 hw2 he => hpos 0 h0δ w (hu0.trans hw1)
          (hw2.trans hτs) he) hu hus
      · push Not at hA
        have hfl : ∀ u, 0 ≤ u → u ≤ s₀ → m ≤ φ'' u := fun u hu1 hu2 => by
          have h1 := hfa u hu1 (hu2.trans hτs)
          have h2 := hA u hu1 hu2
          exact hconv u (hbandτ u hu1 (hu2.trans hτs)).1 (hbandτ u hu1 (hu2.trans hτs)).2
            (abs_le.2 ⟨by linarith, by linarith⟩)
        have h1 := lin_lower (t₀ := 0) hφ' (fun u hu1 hu2 => hfl u hu1 hu2) hs₀
        have e : m * (s₀ - 0) = a := by simp only [s₀, sub_zero]; field_simp
        linarith
    -- and it stays non-negative up to `τ`
    have hfl0 : ∀ u, s₀ ≤ u → u ≤ τ → 0 ≤ φ' u := fun u hu1 hu2 =>
      deriv_barrier hφ' (fun w hw1 hw2 he => hpos 0 h0δ w (hs₀.trans hw1) (hw2.trans hu2) he)
        hd hu1
    have h2 := lin_lower (a := 0) hφ (fun u hu1 hu2 => hfl0 u hu1 hu2) hτs
    have h1 := hph1 s₀ hs₀ hτs le_rfl
    simp only [zero_mul, add_zero] at h2
    linarith

/-- **The convexity input for `φ = ‖γ‖²`** from the band inequality and a speed floor. -/
theorem sphere_conv {γ γ' γ'' : ℝ → E3} {τlo R₁ κ C₁ v₀ : ℝ} (hτ : 0 ≤ τlo)
    (hR₁ : 0 < R₁) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hv₀ : 0 < v₀)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κ * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → v₀ ≤ ‖γ' t‖) :
    ∀ t, τlo ^ 2 ≤ ‖γ t‖ ^ 2 → ‖γ t‖ ^ 2 ≤ R₁ ^ 2 →
      |2 * inner ℝ (γ t) (γ' t)| ≤ 2 * √(κ * v₀ ^ 2 / (2 * (C₁ + 1))) →
      κ * v₀ ^ 2 ≤ 2 * (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) := by
  intro t hlo hhi hd
  set e := κ * v₀ ^ 2 / (2 * (C₁ + 1)) with he
  have he0 : 0 < e := by positivity
  have hlo' : τlo ≤ ‖γ t‖ := (pow_le_pow_iff_left₀ hτ (norm_nonneg _) (by norm_num)).1 hlo
  have hhi' : ‖γ t‖ ≤ R₁ := (pow_le_pow_iff_left₀ (norm_nonneg _) hR₁.le (by norm_num)).1 hhi
  have hin : inner ℝ (γ t) (γ' t) ^ 2 ≤ e := by
    have h1 : |inner ℝ (γ t) (γ' t)| ≤ √e := by
      rw [abs_mul, abs_two] at hd; linarith
    calc inner ℝ (γ t) (γ' t) ^ 2 = |inner ℝ (γ t) (γ' t)| ^ 2 := (sq_abs _).symm
      _ ≤ √e ^ 2 := by gcongr
      _ = e := Real.sq_sqrt he0.le
  have hf := hform t hlo' hhi'
  have hs := hspeed t hlo' hhi'
  have hv2 : v₀ ^ 2 ≤ ‖γ' t‖ ^ 2 := by gcongr
  have hCe : C₁ * e ≤ κ * v₀ ^ 2 / 2 := by
    rw [he, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg v₀, mul_pos hκ (pow_pos hv₀ 2)]
  have : C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ C₁ * e := mul_le_mul_of_nonneg_left hin hC₁
  nlinarith

/-- **W2 with the lower band discharged from the launch.** A launch inside the sphere of radius
`R₁`, with inward radial speed `-2⟪γ 0, γ′ 0⟫ ≤ a ≤ δ` and level `‖γ 0‖² > τlo² + a²/(κv₀²)`,
reaches the sphere at a first time `T > 0`, transversally. -/
theorem exit_of_sphereForm_launch {γ γ' γ'' : ℝ → E3} {τlo R₁ κ C₁ v₀ a : ℝ} (hτ : 0 ≤ τlo)
    (hR₁ : 0 < R₁) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hv₀ : 0 < v₀)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κ * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → v₀ ≤ ‖γ' t‖)
    (h0 : ‖γ 0‖ < R₁) (ha : 0 ≤ a) (haδ : a ≤ 2 * √(κ * v₀ ^ 2 / (2 * (C₁ + 1))))
    (hd0 : -a ≤ 2 * inner ℝ (γ 0) (γ' 0))
    (hlow : τlo ^ 2 + a ^ 2 / (κ * v₀ ^ 2) < ‖γ 0‖ ^ 2) :
    ∃ T, 0 < T ∧ ‖γ T‖ = R₁ ∧ (∀ t, 0 ≤ t → t < T → ‖γ t‖ < R₁) ∧
      0 < inner ℝ (γ T) (γ' T) := by
  have hφ : ∀ t, HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) t :=
    fun t => (hγ t).norm_sq
  have hφ' : ∀ t, HasDerivAt (fun s => 2 * inner ℝ (γ s) (γ' s))
      (2 * (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))) t := by
    intro t
    have := ((hγ t).inner ℝ (hγ' t)).const_mul 2
    convert this using 1
    rw [real_inner_self_eq_norm_sq]; ring
  have hb := band_fwd (φ := fun s => ‖γ s‖ ^ 2) (lo := τlo ^ 2) (hi := R₁ ^ 2)
    (by positivity) ha haδ hφ hφ' (sphere_conv hτ hR₁ hκ hC₁ hv₀ hform hspeed) hd0 hlow
  refine exit_of_sphereForm hτ hR₁ hκ hC₁ hv₀ hγ hγ' hform hspeed h0 fun t ht hlt => ?_
  have := hb t ht fun s hs hs' =>
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hR₁.le (by norm_num)).2 (hlt s hs hs')
  exact (pow_le_pow_iff_left₀ hτ (norm_nonneg _) (by norm_num)).1 this

/-- **Outward or tangent launch.** With `⟪γ 0, γ′ 0⟫ ≥ 0` the lower band needs only
`τlo < ‖γ 0‖`. -/
theorem exit_of_sphereForm_outward {γ γ' γ'' : ℝ → E3} {τlo R₁ κ C₁ v₀ : ℝ} (hτ : 0 ≤ τlo)
    (hR₁ : 0 < R₁) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hv₀ : 0 < v₀)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κ * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → v₀ ≤ ‖γ' t‖)
    (h0 : ‖γ 0‖ < R₁) (hout : 0 ≤ inner ℝ (γ 0) (γ' 0)) (hlev : τlo < ‖γ 0‖) :
    ∃ T, 0 < T ∧ ‖γ T‖ = R₁ ∧ (∀ t, 0 ≤ t → t < T → ‖γ t‖ < R₁) ∧
      0 < inner ℝ (γ T) (γ' T) := by
  refine exit_of_sphereForm_launch (a := 0) hτ hR₁ hκ hC₁ hv₀ hγ hγ' hform hspeed h0 le_rfl
    (by positivity) (by linarith) ?_
  have : τlo ^ 2 < ‖γ 0‖ ^ 2 := by gcongr
  simpa using this

/-- **W2 from a relative slope bound** (review N2 of #1774). With the speed floor written as
`v₀ = s‖γ′ 0‖` and the launch's relative radial slope `|⟪γ 0, γ′ 0⟫| ≤ η‖γ′ 0‖`, the launch
inputs of `exit_of_sphereForm_launch` reduce to two speed-free conditions:
`η ≤ s√(κ/(2(C₁+1)))` and `τlo² + 4η²/(κs²) < ‖γ 0‖²`. In the kernel family's support the
`ζ` cut `xλ² < 3κ` gives `η = O(√x)` (radial speed `O(x²λ)`, tangential `≍ x`), so both hold
once the collar is thin. -/
theorem exit_of_sphereForm_slope {γ γ' γ'' : ℝ → E3} {τlo R₁ κ C₁ s η : ℝ} (hτ : 0 ≤ τlo)
    (hR₁ : 0 < R₁) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hs : 0 < s) (hv : γ' 0 ≠ 0)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κ * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → s * ‖γ' 0‖ ≤ ‖γ' t‖)
    (h0 : ‖γ 0‖ < R₁) (hslope : |inner ℝ (γ 0) (γ' 0)| ≤ η * ‖γ' 0‖)
    (hη : η ≤ s * √(κ / (2 * (C₁ + 1))))
    (hlev : τlo ^ 2 + 4 * η ^ 2 / (κ * s ^ 2) < ‖γ 0‖ ^ 2) :
    ∃ T, 0 < T ∧ ‖γ T‖ = R₁ ∧ (∀ t, 0 ≤ t → t < T → ‖γ t‖ < R₁) ∧
      0 < inner ℝ (γ T) (γ' T) := by
  have hn : 0 < ‖γ' 0‖ := norm_pos_iff.2 hv
  have hη0 : 0 ≤ η := by
    by_contra h
    push Not at h
    have := (abs_nonneg _).trans hslope
    nlinarith
  have hC : 0 < 2 * (C₁ + 1) := by positivity
  refine exit_of_sphereForm_launch (a := 2 * η * ‖γ' 0‖) hτ hR₁ hκ hC₁ (by positivity) hγ hγ'
    hform hspeed h0 (by positivity) ?_ ?_ ?_
  · have e : √(κ * (s * ‖γ' 0‖) ^ 2 / (2 * (C₁ + 1))) = s * ‖γ' 0‖ * √(κ / (2 * (C₁ + 1))) := by
      rw [show κ * (s * ‖γ' 0‖) ^ 2 / (2 * (C₁ + 1)) =
          (s * ‖γ' 0‖) ^ 2 * (κ / (2 * (C₁ + 1))) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [e]
    have := mul_le_mul_of_nonneg_right hη (le_of_lt hn)
    nlinarith
  · have := neg_abs_le (inner ℝ (γ 0) (γ' 0))
    linarith
  · have e : (2 * η * ‖γ' 0‖) ^ 2 / (κ * (s * ‖γ' 0‖) ^ 2) = 4 * η ^ 2 / (κ * s ^ 2) := by
      field_simp
      ring
    rw [e]
    exact hlev

/-! ## The speed floor -/

/-- The derivative of the energy `G(γ)(γ′, γ′)` along a `C²` curve. -/
theorem hasDerivAt_energy {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hG : Differentiable ℝ G)
    {γ γ' γ'' : ℝ → E3} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t) (t : ℝ) :
    HasDerivAt (fun s => G (γ s) (γ' s) (γ' s))
      (fderiv ℝ G (γ t) (γ' t) (γ' t) (γ' t) + G (γ t) (γ'' t) (γ' t) +
        G (γ t) (γ' t) (γ'' t)) t := by
  have h1 : HasDerivAt (fun s => G (γ s)) (fderiv ℝ G (γ t) (γ' t)) t :=
    HasFDerivAt.comp_hasDerivAt (f := γ) (l := G) t (hG (γ t)).hasFDerivAt (hγ t)
  have h3 := (h1.clm_apply (hγ' t)).clm_apply (hγ' t)
  convert h3 using 1

/-- **Energy conservation.** For a symmetric `G` and a curve with `2G(γ″, γ′) = -DG[γ′](γ′, γ′)`
(the geodesic equation tested against `γ′`), `G(γ)(γ′, γ′)` is constant. -/
theorem energy_const {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hG : Differentiable ℝ G)
    (hsymm : ∀ x u w, G x u w = G x w u) {γ γ' γ'' : ℝ → E3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hgeo : ∀ t, 2 * G (γ t) (γ'' t) (γ' t) = -fderiv ℝ G (γ t) (γ' t) (γ' t) (γ' t)) (t : ℝ) :
    G (γ t) (γ' t) (γ' t) = G (γ 0) (γ' 0) (γ' 0) := by
  have hd : ∀ s, HasDerivAt (fun s => G (γ s) (γ' s) (γ' s)) 0 s := fun s => by
    have := hasDerivAt_energy hG hγ hγ' s
    convert this using 1
    rw [hsymm (γ s) (γ' s) (γ'' s)]
    linarith [hgeo s]
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Speed floor at one time** (VACUITY_AUDIT G13): energy conservation with coercivity only at
the launch (`c‖γ′ 0‖² ≤ G(γ′ 0, γ′ 0)`) and the upper bound only at the time `t` in question gives
`‖γ′ t‖ ≥ √(c/B) ‖γ′ 0‖`. So on a window the bounds are needed only at the window's times. -/
theorem speed_floor_at {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hG : Differentiable ℝ G)
    (hsymm : ∀ x u w, G x u w = G x w u) {γ γ' γ'' : ℝ → E3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hgeo : ∀ t, 2 * G (γ t) (γ'' t) (γ' t) = -fderiv ℝ G (γ t) (γ' t) (γ' t) (γ' t))
    {c B : ℝ} (hB : 0 < B) (hlow0 : c * ‖γ' 0‖ ^ 2 ≤ G (γ 0) (γ' 0) (γ' 0)) {t : ℝ}
    (hupt : G (γ t) (γ' t) (γ' t) ≤ B * ‖γ' t‖ ^ 2) :
    √(c / B) * ‖γ' 0‖ ≤ ‖γ' t‖ := by
  have hE := energy_const hG hsymm hγ hγ' hgeo t
  have h : c / B * ‖γ' 0‖ ^ 2 ≤ ‖γ' t‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    linarith
  rcases le_or_gt (c / B) 0 with hc | hc
  · rw [Real.sqrt_eq_zero'.2 hc, zero_mul]; exact norm_nonneg _
  calc √(c / B) * ‖γ' 0‖ = √(c / B * ‖γ' 0‖ ^ 2) := by
        rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ √(‖γ' t‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖γ' t‖ := Real.sqrt_sq (norm_nonneg _)

/-- **Speed floor on a set of times** (VACUITY_AUDIT G13): coercivity at the launch and the upper
bound on the window's times `T` give the floor on `T`. -/
theorem speed_floor_on {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hG : Differentiable ℝ G)
    (hsymm : ∀ x u w, G x u w = G x w u) {γ γ' γ'' : ℝ → E3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hgeo : ∀ t, 2 * G (γ t) (γ'' t) (γ' t) = -fderiv ℝ G (γ t) (γ' t) (γ' t) (γ' t))
    {c B : ℝ} (hB : 0 < B) (hlow0 : c * ‖γ' 0‖ ^ 2 ≤ G (γ 0) (γ' 0) (γ' 0)) {T : Set ℝ}
    (hup : ∀ t ∈ T, G (γ t) (γ' t) (γ' t) ≤ B * ‖γ' t‖ ^ 2) :
    ∀ t ∈ T, √(c / B) * ‖γ' 0‖ ≤ ‖γ' t‖ := fun t ht =>
  speed_floor_at hG hsymm hγ hγ' hgeo hB hlow0 (hup t ht)

/-- **Speed floor.** Under energy conservation and `c‖v‖² ≤ G(v, v) ≤ B‖v‖²` along the curve,
`‖γ′ t‖ ≥ √(c/B) ‖γ′ 0‖`. -/
theorem speed_floor {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hG : Differentiable ℝ G)
    (hsymm : ∀ x u w, G x u w = G x w u) {γ γ' γ'' : ℝ → E3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hgeo : ∀ t, 2 * G (γ t) (γ'' t) (γ' t) = -fderiv ℝ G (γ t) (γ' t) (γ' t) (γ' t))
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hlow : ∀ t, c * ‖γ' t‖ ^ 2 ≤ G (γ t) (γ' t) (γ' t))
    (hup : ∀ t, G (γ t) (γ' t) (γ' t) ≤ B * ‖γ' t‖ ^ 2) (t : ℝ) :
    √(c / B) * ‖γ' 0‖ ≤ ‖γ' t‖ := by
  have hE := energy_const hG hsymm hγ hγ' hgeo t
  have h : c / B * ‖γ' 0‖ ^ 2 ≤ ‖γ' t‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    have := hlow 0; have := hup t
    linarith
  calc √(c / B) * ‖γ' 0‖ = √(c / B * ‖γ' 0‖ ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ √(‖γ' t‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖γ' t‖ := Real.sqrt_sq (norm_nonneg _)

/-- **Speed floor for a `G`-geodesic** `γ″ = -Γ(γ)(γ′, γ′)`, with the first-kind Christoffel
identity `2G(Γ(v, v), v) = DG[v](v, v)` (true for the Levi-Civita `Γ` of `G`:
`G(Γ(v, v), w) = DG[v](v, w) - ½DG[w](v, v)` at `w = v`). -/
theorem speed_floor_of_chr {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hG : Differentiable ℝ G)
    (hsymm : ∀ x u w, G x u w = G x w u) {Γ : E3 → E3 → E3 → E3}
    (hΓ : ∀ x v, 2 * G x (Γ x v v) v = fderiv ℝ G x v v v) {γ γ' γ'' : ℝ → E3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hgeod : ∀ t, γ'' t = -Γ (γ t) (γ' t) (γ' t))
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hlow : ∀ t, c * ‖γ' t‖ ^ 2 ≤ G (γ t) (γ' t) (γ' t))
    (hup : ∀ t, G (γ t) (γ' t) (γ' t) ≤ B * ‖γ' t‖ ^ 2) (t : ℝ) :
    √(c / B) * ‖γ' 0‖ ≤ ‖γ' t‖ :=
  speed_floor hG hsymm hγ hγ' (fun s => by rw [hgeod s, map_neg, ← hΓ]; simp) hc hB hlow hup t

/-! ## Exit times as functions of the launch -/

/-- The first time `t ≥ 0` with `c ≤ f(p, t)` (`0` if there is none). -/
def hitTime {X : Type*} (f : X × ℝ → ℝ) (c : ℝ) (p : X) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ c ≤ f (p, t)}

section hit

variable {X : Type*} [TopologicalSpace X] {f : X × ℝ → ℝ} {c : ℝ}

theorem isClosed_hitSet (hf : Continuous f) (p : X) :
    IsClosed {t : ℝ | 0 ≤ t ∧ c ≤ f (p, t)} :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_const (hf.comp (Continuous.prodMk_right p)))

omit [TopologicalSpace X] in
theorem bddBelow_hitSet (p : X) : BddBelow {t : ℝ | 0 ≤ t ∧ c ≤ f (p, t)} :=
  ⟨0, fun _ hu => hu.1⟩

theorem hitTime_mem (hf : Continuous f) {p : X} (hex : ∃ t, 0 ≤ t ∧ c ≤ f (p, t)) :
    0 ≤ hitTime f c p ∧ c ≤ f (p, hitTime f c p) :=
  (isClosed_hitSet hf p).csInf_mem hex (bddBelow_hitSet p)

omit [TopologicalSpace X] in
theorem lt_of_lt_hitTime {p : X} {t : ℝ} (ht : 0 ≤ t) (htτ : t < hitTime f c p) :
    f (p, t) < c := by
  by_contra h
  push Not at h
  exact absurd (csInf_le (bddBelow_hitSet p) ⟨ht, h⟩) (not_le.2 htτ)

theorem hitTime_le_iff (hf : Continuous f) {p : X} (hex : ∃ t, 0 ≤ t ∧ c ≤ f (p, t)) (s : ℝ) :
    hitTime f c p ≤ s ↔ ∃ t, 0 ≤ t ∧ t ≤ s ∧ c ≤ f (p, t) := by
  constructor
  · intro h
    exact ⟨_, (hitTime_mem hf hex).1, h, (hitTime_mem hf hex).2⟩
  · rintro ⟨t, ht0, hts, htc⟩
    exact (csInf_le (bddBelow_hitSet p) ⟨ht0, htc⟩).trans hts

/-- If the launch starts below the level, the hit is exactly at the level. -/
theorem hitTime_eq (hf : Continuous f) {p : X} (hex : ∃ t, 0 ≤ t ∧ c ≤ f (p, t))
    (h0 : f (p, 0) < c) : f (p, hitTime f c p) = c := by
  obtain ⟨hτ0, hτc⟩ := hitTime_mem hf hex
  have hcont : Continuous fun t => f (p, t) := hf.comp (Continuous.prodMk_right p)
  obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc hτ0 hcont.continuousOn ⟨h0.le, hτc⟩
  have : hitTime f c p ≤ s := csInf_le (bddBelow_hitSet p) ⟨hs.1, hseq.ge⟩
  rw [le_antisymm hs.2 this] at hseq
  exact hseq

/-- A higher level is hit strictly later. -/
theorem hitTime_lt_hitTime (hf : Continuous f) {p : X} {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (hex : ∃ t, 0 ≤ t ∧ c₂ ≤ f (p, t)) (h0 : f (p, 0) < c₁) :
    hitTime f c₁ p < hitTime f c₂ p := by
  have hex₁ : ∃ t, 0 ≤ t ∧ c₁ ≤ f (p, t) :=
    let ⟨t, ht, htc⟩ := hex; ⟨t, ht, hc.le.trans htc⟩
  have h₂ := hitTime_mem hf hex
  have hle : hitTime f c₁ p ≤ hitTime f c₂ p :=
    csInf_le (bddBelow_hitSet p) ⟨h₂.1, hc.le.trans h₂.2⟩
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have := hitTime_eq hf hex₁ h0
    rw [h] at this
    linarith [h₂.2]

/-- **The exit time is measurable in the launch.** `{p | τ p ≤ s}` is the projection of the closed
set `{(p, t) : t ∈ [0, s], c ≤ f(p, t)}` along the compact `[0, s]`, so it is closed. -/
theorem measurable_hitTime [MeasurableSpace X] [OpensMeasurableSpace X] (hf : Continuous f)
    (hex : ∀ p, ∃ t, 0 ≤ t ∧ c ≤ f (p, t)) : Measurable (hitTime f c) := by
  refine measurable_of_Iic fun s => ?_
  have hset : hitTime f c ⁻¹' Iic s =
      Prod.fst '' {q : X × Icc (0 : ℝ) s | c ≤ f (q.1, (q.2 : ℝ))} := by
    ext p
    simp only [mem_preimage, mem_Iic, hitTime_le_iff hf (hex p), mem_image, mem_ofPred_eq,
      Prod.exists, Subtype.exists, mem_Icc, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨t, ht0, hts, htc⟩; exact ⟨t, ⟨ht0, hts⟩, htc⟩
    · rintro ⟨t, ⟨ht0, hts⟩, htc⟩; exact ⟨t, ht0, hts, htc⟩
  rw [hset]
  refine (isClosedMap_fst_of_compactSpace _ ?_).measurableSet
  exact isClosed_le continuous_const
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

end hit

/-- At the first hit from below the derivative in `t` is non-negative. -/
theorem deriv_nonneg_at_hitTime {φ φ' : ℝ → ℝ} {c τ : ℝ} (hτ : 0 < τ)
    (hφ : HasDerivAt φ (φ' τ) τ) (hτc : φ τ = c) (hbefore : ∀ t, 0 ≤ t → t < τ → φ t < c) :
    0 ≤ φ' τ := by
  have hlim := hφ.tendsto_slope_zero_left
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show -τ < 0 by linarith), self_mem_nhdsWithin] with t ht ht0
  have hlt : φ (τ + t) < c := hbefore _ (by linarith [ht.1]) (by linarith [ht.2])
  simp only [smul_eq_mul]
  have : t < 0 := ht0
  have := inv_lt_zero.2 this
  nlinarith

/-! ## The shell window -/

/-- `‖Φ(p, t)‖²` forward, the radial function of the launch `p`. -/
def fwdR {X : Type*} (Φ : X × ℝ → E3) (q : X × ℝ) : ℝ := ‖Φ q‖ ^ 2

/-- `‖Φ(p, -t)‖²`, the same backward in time. -/
def bwdR {X : Type*} (Φ : X × ℝ → E3) (q : X × ℝ) : ℝ := ‖Φ (q.1, -q.2)‖ ^ 2

/-- The window ends `(a′, a″, b″, b′)`: backward and forward exits from the levels
`‖z‖² = R² + x/2` (`shellX = -x/2`) and `R² + x/4` (`shellX = -x/4`). -/
def shellEnds {X : Type*} (Φ : X × ℝ → E3) (R x : ℝ) (p : X) : ℝ × ℝ × ℝ × ℝ :=
  (-hitTime (bwdR Φ) (R ^ 2 + x / 2) p, -hitTime (bwdR Φ) (R ^ 2 + x / 4) p,
    hitTime (fwdR Φ) (R ^ 2 + x / 4) p, hitTime (fwdR Φ) (R ^ 2 + x / 2) p)

/-- The chord window `ϑ_w(p, t)` of the launch `p`. -/
def shellWindow {X : Type*} (Φ : X × ℝ → E3) (R x : ℝ) (p : X) (t : ℝ) : ℝ :=
  windowFn (shellEnds Φ R x p).1 (shellEnds Φ R x p).2.1 (shellEnds Φ R x p).2.2.1
    (shellEnds Φ R x p).2.2.2 t

section shell

variable {X : Type*} [TopologicalSpace X] {Φ : X × ℝ → E3} {R x : ℝ}

theorem continuous_fwdR (hΦ : Continuous Φ) : Continuous (fwdR Φ) :=
  (continuous_norm.comp hΦ).pow 2

theorem continuous_bwdR (hΦ : Continuous Φ) : Continuous (bwdR Φ) :=
  (continuous_norm.comp (hΦ.comp (continuous_fst.prodMk continuous_snd.neg))).pow 2

/-- **The window is jointly measurable** in the launch and `t`, given that the four exits exist. -/
theorem measurable_shellWindow [MeasurableSpace X] [OpensMeasurableSpace X] (hΦ : Continuous Φ)
    (hexf : ∀ p, ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, t)‖ ^ 2)
    (hexb : ∀ p, ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, -t)‖ ^ 2) (hx : 0 ≤ x) :
    Measurable fun q : X × ℝ => shellWindow Φ R x q.1 q.2 := by
  have hf4 : ∀ p, ∃ t, 0 ≤ t ∧ R ^ 2 + x / 4 ≤ fwdR Φ (p, t) := fun p =>
    let ⟨t, ht, h⟩ := hexf p; ⟨t, ht, le_trans (by linarith) h⟩
  have hb4 : ∀ p, ∃ t, 0 ≤ t ∧ R ^ 2 + x / 4 ≤ bwdR Φ (p, t) := fun p =>
    let ⟨t, ht, h⟩ := hexb p; ⟨t, ht, le_trans (by linarith) h⟩
  exact measurable_windowFn (a₁ := fun p => -hitTime (bwdR Φ) (R ^ 2 + x / 2) p)
    (a₂ := fun p => -hitTime (bwdR Φ) (R ^ 2 + x / 4) p)
    (b₂ := fun p => hitTime (fwdR Φ) (R ^ 2 + x / 4) p)
    (b₁ := fun p => hitTime (fwdR Φ) (R ^ 2 + x / 2) p)
    (measurable_hitTime (continuous_bwdR hΦ) hexb).neg
    (measurable_hitTime (continuous_bwdR hΦ) hb4).neg
    (measurable_hitTime (continuous_fwdR hΦ) hf4)
    (measurable_hitTime (continuous_fwdR hΦ) hexf)

/-- **Order of the ends**: `a′ < a″ ≤ 0 ≤ b″ < b′` for a launch inside the level `R² + x/4`. -/
theorem shellEnds_order (hΦ : Continuous Φ) (hx : 0 < x) {p : X}
    (hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, t)‖ ^ 2)
    (hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, -t)‖ ^ 2)
    (h0 : ‖Φ (p, 0)‖ ^ 2 < R ^ 2 + x / 4) :
    (shellEnds Φ R x p).1 < (shellEnds Φ R x p).2.1 ∧ (shellEnds Φ R x p).2.1 ≤ 0 ∧
      0 ≤ (shellEnds Φ R x p).2.2.1 ∧ (shellEnds Φ R x p).2.2.1 < (shellEnds Φ R x p).2.2.2 := by
  have hc : R ^ 2 + x / 4 < R ^ 2 + x / 2 := by linarith
  have hf4 : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 4 ≤ fwdR Φ (p, t) :=
    let ⟨t, ht, h⟩ := hexf; ⟨t, ht, hc.le.trans h⟩
  have hb4 : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 4 ≤ bwdR Φ (p, t) :=
    let ⟨t, ht, h⟩ := hexb; ⟨t, ht, hc.le.trans h⟩
  have h0b : bwdR Φ (p, 0) < R ^ 2 + x / 4 := by simpa [bwdR] using h0
  refine ⟨neg_lt_neg (hitTime_lt_hitTime (continuous_bwdR hΦ) hc hexb h0b),
    neg_nonpos.2 (hitTime_mem (continuous_bwdR hΦ) hb4).1,
    (hitTime_mem (continuous_fwdR hΦ) hf4).1,
    hitTime_lt_hitTime (continuous_fwdR hΦ) hc hexf h0⟩

/-- **Off `[a″, b″]` the curve is outside the closed `R`-ball**, when `(‖γ‖²)″ ≥ 0` wherever
`‖γ‖ > R` (e.g. `G` Euclidean there, `γ″ = 0`). -/
theorem shellWindow_outside (hΦ : Continuous Φ) (hx : 0 < x) {p : X}
    {φ' φ'' : ℝ → ℝ} (hd : ∀ s, HasDerivAt (fun t => ‖Φ (p, t)‖ ^ 2) (φ' s) s)
    (hd' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hconv : ∀ s, R ^ 2 < ‖Φ (p, s)‖ ^ 2 → 0 ≤ φ'' s)
    (hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, t)‖ ^ 2)
    (hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, -t)‖ ^ 2)
    (h0 : ‖Φ (p, 0)‖ ^ 2 < R ^ 2 + x / 4) :
    ∀ t ∉ Icc (shellEnds Φ R x p).2.1 (shellEnds Φ R x p).2.2.1, R < ‖Φ (p, t)‖ := by
  have hc : R ^ 2 + x / 4 < R ^ 2 + x / 2 := by linarith
  have hf4 : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 4 ≤ fwdR Φ (p, t) :=
    let ⟨t, ht, h⟩ := hexf; ⟨t, ht, hc.le.trans h⟩
  have hb4 : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 4 ≤ bwdR Φ (p, t) :=
    let ⟨t, ht, h⟩ := hexb; ⟨t, ht, hc.le.trans h⟩
  have h0b : bwdR Φ (p, 0) < R ^ 2 + x / 4 := by simpa [bwdR] using h0
  set b := hitTime (fwdR Φ) (R ^ 2 + x / 4) p
  set τb := hitTime (bwdR Φ) (R ^ 2 + x / 4) p
  have hbm := hitTime_mem (continuous_fwdR hΦ) hf4
  have hτm := hitTime_mem (continuous_bwdR hΦ) hb4
  have hbeq : ‖Φ (p, b)‖ ^ 2 = R ^ 2 + x / 4 := hitTime_eq (continuous_fwdR hΦ) hf4 h0
  have hτeq : ‖Φ (p, -τb)‖ ^ 2 = R ^ 2 + x / 4 := hitTime_eq (continuous_bwdR hΦ) hb4 h0b
  have hb0 : 0 < b := by
    by_contra hn
    have hb : b = 0 := le_antisymm (not_lt.1 hn) hbm.1
    rw [hb] at hbeq; linarith
  have hτ0 : 0 < τb := by
    by_contra hn
    have hb : τb = 0 := le_antisymm (not_lt.1 hn) hτm.1
    rw [hb, neg_zero] at hτeq; linarith
  -- outgoing at `b`
  have hvb : 0 ≤ φ' b := deriv_nonneg_at_hitTime hb0 (hd b) hbeq
    fun t ht htb => lt_of_lt_hitTime (f := fwdR Φ) ht htb
  -- incoming at `-τb` (outgoing for the reversed curve)
  have hva : φ' (-τb) ≤ 0 := by
    have hrev : HasDerivAt (fun t => ‖Φ (p, -t)‖ ^ 2) (-φ' (-τb)) τb := by
      have := (hd (-τb)).comp τb (hasDerivAt_neg τb)
      simpa [Function.comp_def] using this
    have := deriv_nonneg_at_hitTime (φ' := fun _ => -φ' (-τb)) hτ0 hrev hτeq
      fun t ht htb => lt_of_lt_hitTime (f := bwdR Φ) ht htb
    linarith
  have hout := outside_off_window (c := R ^ 2 + x / 8) (L := R ^ 2) (by linarith) hd hd'
    hconv (by rw [hτeq]; linarith) (by rw [hbeq]; linarith) hva hvb
  intro t ht
  have h1 : R ^ 2 + x / 8 < ‖Φ (p, t)‖ ^ 2 := hout t (by simpa [shellEnds] using ht)
  by_contra hc'
  push Not at hc'
  have : ‖Φ (p, t)‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc' 2
  linarith

/-- **Pointwise window identity** (review N1 of #1774): for `F` vanishing wherever the curve is
outside the closed `R`-ball, `ϑ_w(p, t) · F(t) = F(t)` at every `t`, so bounds on windowed
integrands (and their derivatives in the launch) are bounds on unwindowed ones. -/
theorem shellWindow_mul_eq (hΦ : Continuous Φ) (hx : 0 < x) {p : X}
    {φ' φ'' : ℝ → ℝ} (hd : ∀ s, HasDerivAt (fun t => ‖Φ (p, t)‖ ^ 2) (φ' s) s)
    (hd' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hconv : ∀ s, R ^ 2 < ‖Φ (p, s)‖ ^ 2 → 0 ≤ φ'' s)
    (hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, t)‖ ^ 2)
    (hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, -t)‖ ^ 2)
    (h0 : ‖Φ (p, 0)‖ ^ 2 < R ^ 2 + x / 4) {F : ℝ → ℂ}
    (hF : ∀ t, R < ‖Φ (p, t)‖ → F t = 0) (t : ℝ) :
    (shellWindow Φ R x p t : ℂ) * F t = F t := by
  obtain ⟨h1, -, -, h4⟩ := shellEnds_order hΦ hx hexf hexb h0
  by_cases ht : t ∈ Icc (shellEnds Φ R x p).2.1 (shellEnds Φ R x p).2.2.1
  · rw [shellWindow, windowFn_eq_one h1 h4 ht]; simp
  · rw [hF t (shellWindow_outside hΦ hx hd hd' hconv hexf hexb h0 t ht)]; simp

/-- The real-valued form of `shellWindow_mul_eq`. -/
theorem shellWindow_mul_eq_real (hΦ : Continuous Φ) (hx : 0 < x) {p : X}
    {φ' φ'' : ℝ → ℝ} (hd : ∀ s, HasDerivAt (fun t => ‖Φ (p, t)‖ ^ 2) (φ' s) s)
    (hd' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hconv : ∀ s, R ^ 2 < ‖Φ (p, s)‖ ^ 2 → 0 ≤ φ'' s)
    (hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, t)‖ ^ 2)
    (hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, -t)‖ ^ 2)
    (h0 : ‖Φ (p, 0)‖ ^ 2 < R ^ 2 + x / 4) {F : ℝ → ℝ}
    (hF : ∀ t, R < ‖Φ (p, t)‖ → F t = 0) (t : ℝ) :
    shellWindow Φ R x p t * F t = F t := by
  obtain ⟨h1, -, -, h4⟩ := shellEnds_order hΦ hx hexf hexb h0
  by_cases ht : t ∈ Icc (shellEnds Φ R x p).2.1 (shellEnds Φ R x p).2.2.1
  · rw [shellWindow, windowFn_eq_one h1 h4 ht, one_mul]
  · rw [hF t (shellWindow_outside hΦ hx hd hd' hconv hexf hexb h0 t ht), mul_zero]

/-- **The chord identity for the shell window**: for any `F` vanishing wherever the curve is
outside the closed `R`-ball, `∫ ϑ_w F = ∫_{[a′, b′]} F`. -/
theorem shellWindow_chord (hΦ : Continuous Φ) (hx : 0 < x) {p : X}
    {φ' φ'' : ℝ → ℝ} (hd : ∀ s, HasDerivAt (fun t => ‖Φ (p, t)‖ ^ 2) (φ' s) s)
    (hd' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hconv : ∀ s, R ^ 2 < ‖Φ (p, s)‖ ^ 2 → 0 ≤ φ'' s)
    (hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, t)‖ ^ 2)
    (hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, -t)‖ ^ 2)
    (h0 : ‖Φ (p, 0)‖ ^ 2 < R ^ 2 + x / 4) {F : ℝ → ℂ}
    (hF : ∀ t, R < ‖Φ (p, t)‖ → F t = 0) :
    ∫ t, (shellWindow Φ R x p t : ℂ) * F t =
      ∫ t in Icc (shellEnds Φ R x p).1 (shellEnds Φ R x p).2.2.2, F t := by
  obtain ⟨h1, -, -, h4⟩ := shellEnds_order hΦ hx hexf hexb h0
  exact integral_window_eq h1 h4 fun t _ ht =>
    hF t (shellWindow_outside hΦ hx hd hd' hconv hexf hexb h0 t ht)

/-- Real-variable width floor: from level `c₁` to level `c₂ > c₁` with `φ′ ≤ V` takes time
`≥ (c₂ - c₁)/V`. -/
theorem width_floor {φ φ' : ℝ → ℝ} {t₁ t₂ c₁ c₂ V : ℝ} (hV : 0 < V)
    (hd : ∀ s, HasDerivAt φ (φ' s) s) (hφV : ∀ s, φ' s ≤ V) (h12 : t₁ ≤ t₂)
    (h1 : φ t₁ = c₁) (h2 : φ t₂ = c₂) : (c₂ - c₁) / V ≤ t₂ - t₁ := by
  have := lin_lower (φ := fun s => -φ s) (a := -V) (fun s => (hd s).neg)
    (fun s _ _ => by linarith [hφV s]) h12
  rw [div_le_iff₀ hV]
  nlinarith

/-- **Width floors of the window** (review N1 for the `normalFn` factor): with `|φ′| ≤ V` for
`φ = ‖Φ(p, ·)‖²`, both transitions take time `≥ x/(4V)`: `x/(4V) ≤ b′ - b″` and
`x/(4V) ≤ a″ - a′`. Kept for reference only: by `kernel2box/k2b5/RULING_WINDOW_CK.md`
(12-31) the window enters the bounds only through measurability, so no kernel or symbol bound
should use this. -/
theorem shellEnds_width (hΦ : Continuous Φ) (hx : 0 < x) {p : X} {φ' : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt (fun t => ‖Φ (p, t)‖ ^ 2) (φ' s) s) {V : ℝ} (hV : 0 < V)
    (hφV : ∀ s, |φ' s| ≤ V)
    (hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, t)‖ ^ 2)
    (hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖Φ (p, -t)‖ ^ 2)
    (h0 : ‖Φ (p, 0)‖ ^ 2 < R ^ 2 + x / 4) :
    x / (4 * V) ≤ (shellEnds Φ R x p).2.2.2 - (shellEnds Φ R x p).2.2.1 ∧
      x / (4 * V) ≤ (shellEnds Φ R x p).2.1 - (shellEnds Φ R x p).1 := by
  have hc : R ^ 2 + x / 4 < R ^ 2 + x / 2 := by linarith
  have hf4 : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 4 ≤ fwdR Φ (p, t) :=
    let ⟨t, ht, h⟩ := hexf; ⟨t, ht, hc.le.trans h⟩
  have hb4 : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 4 ≤ bwdR Φ (p, t) :=
    let ⟨t, ht, h⟩ := hexb; ⟨t, ht, hc.le.trans h⟩
  have h0b : bwdR Φ (p, 0) < R ^ 2 + x / 4 := by simpa [bwdR] using h0
  have e : (R ^ 2 + x / 2 - (R ^ 2 + x / 4)) / V = x / (4 * V) := by field_simp; ring
  obtain ⟨-, -, -, hlt⟩ := shellEnds_order hΦ hx hexf hexb h0
  have hlt' := (shellEnds_order hΦ hx hexf hexb h0).1
  constructor
  · have := width_floor (φ := fun t => ‖Φ (p, t)‖ ^ 2) hV hd
      (fun s => (le_abs_self _).trans (hφV s)) hlt.le (hitTime_eq (continuous_fwdR hΦ) hf4 h0)
      (hitTime_eq (continuous_fwdR hΦ) hexf (h0.trans hc))
    linarith
  · have hdb : ∀ s, HasDerivAt (fun t => ‖Φ (p, -t)‖ ^ 2) (-φ' (-s)) s := fun s => by
      have := (hd (-s)).comp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using this
    have hlt2 : hitTime (bwdR Φ) (R ^ 2 + x / 4) p ≤ hitTime (bwdR Φ) (R ^ 2 + x / 2) p := by
      simp only [shellEnds] at hlt'; linarith
    have := width_floor (φ := fun t => ‖Φ (p, -t)‖ ^ 2) hV hdb
      (fun s => (neg_le_abs _).trans (hφV _)) hlt2
      (hitTime_eq (continuous_bwdR hΦ) hb4 h0b)
      (hitTime_eq (continuous_bwdR hΦ) hexb (h0b.trans hc))
    simp only [shellEnds]
    linarith

end shell

end MathlibExt.Analysis.Scattering.ShellChordWindowBand3D
