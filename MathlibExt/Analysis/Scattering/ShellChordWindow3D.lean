/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The chord window of the normal operator and the exits that define it (tensor rigidity, K2B-5)

Ruling `end/RULING_BDRY_NOREENTRY.md` 22:05Z/22:10Z (with `end/REVIEW_RULING_2205.md` W1, Q1, W2):
the normal
operator `N` gets a window factor `ϑ_w` inside its ray integral. `ϑ_w = 1` on `[a″, b″]` and `0` off
`(a′, b′)`. Here
`a′ < a″ ≤ b″ < b′` are the exit times of the curve from `{shellX > -x_ext/2}` and `{shellX >
-x_ext/4}`, with
`shellX R z = R² - ‖z‖²`, so they lie outside the sphere `S_R`, where `G` is Euclidean. Then `[a′,
b′]` is a chord of the
radius-`R` ball, and the windowed ray integral is the chord's `IgRay`.

## Main results

* `windowFn` and `windowFn_eq_one`, `windowFn_eq_zero`, `windowFn_nonneg`, `windowFn_le_one`,
  `measurable_windowFn`:
  a smooth `[0, 1]` window built from `Real.smoothTransition`, jointly measurable when its four ends
  are.
* `integral_window_eq` (the chord identity): if the integrand vanishes on `[a′, b′] \ [a″, b″]` (the
  curve is
  outside the ball there), then `∫ ϑ_w F = ∫_{[a′, b′]} F`. With `F = 1_{ball R}(γ) ⟪γ′ ⊗ γ′, f(γ)⟫`
  this is
  `IgRay R f γ γ′ a′ b′` of #1725's `ShellGlobalChart3D`.
* `lt_norm_of_shellX_neg`: `R² - ‖z‖² < 0` puts `z` outside the closed ball (so the window's ends
  are chord ends,
  and the integrand vanishes between the exits).
* W2, the exits exist (`exit_fwd`, `exit_of_sphereForm`): along a curve with `‖γ‖² < R₁²` at `t =
  0`, if
  `κ‖γ′‖² - C₁⟪γ, γ′⟫² ≤ ‖γ′‖² + ⟪γ, γ″⟫` on the band `τlo ≤ ‖γ‖ ≤ R₁` (the convex extension's
  `sphereForm` with
  `γ″ = -chrBil`, so `(‖γ‖²)″ = 2 · sphereForm`), with a speed floor `v₀` there and the curve
  staying above `τlo`
  until it reaches `R₁` (the named lower band), there is a first time `T > 0` with `‖γ T‖ = R₁` and
  a transversal
  exit `⟪γ T, γ′ T⟫ > 0`. The core is the real-variable `exit_fwd`, with the barrier
  `deriv_barrier`: `φ′` cannot
  fall through a level `|c| ≤ δ` where `φ″ ≥ m > 0`.

Credit: the strictly convex foliation condition is Stefanov–Uhlmann–Vasy's (arXiv:1410.5145). The
barrier argument is
classical.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace MathlibExt.Analysis.Scattering.ShellChordWindow3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The window factor -/

/-- The window `ϑ_w(t)`: `1` on `[a″, b″]`, `0` off `(a′, b′)`, smooth, with values in `[0, 1]`. -/
def windowFn (a₁ a₂ b₂ b₁ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a₁) / (a₂ - a₁)) * Real.smoothTransition ((b₁ - t) / (b₁ - b₂))

theorem windowFn_eq_one {a₁ a₂ b₂ b₁ t : ℝ} (ha : a₁ < a₂) (hb : b₂ < b₁) (ht : t ∈ Icc a₂ b₂) :
    windowFn a₁ a₂ b₂ b₁ t = 1 := by
  have h1 : 1 ≤ (t - a₁) / (a₂ - a₁) := by rw [le_div_iff₀ (by linarith)]; linarith [ht.1]
  have h2 : 1 ≤ (b₁ - t) / (b₁ - b₂) := by rw [le_div_iff₀ (by linarith)]; linarith [ht.2]
  simp [windowFn, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]

theorem windowFn_eq_zero {a₁ a₂ b₂ b₁ t : ℝ} (ha : a₁ < a₂) (hb : b₂ < b₁) (ht : t ∉ Ioo a₁ b₁) :
    windowFn a₁ a₂ b₂ b₁ t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with h | h
  · have : (t - a₁) / (a₂ - a₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [windowFn, Real.smoothTransition.zero_of_nonpos this]
  · have : (b₁ - t) / (b₁ - b₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [windowFn, Real.smoothTransition.zero_of_nonpos this]

theorem windowFn_nonneg (a₁ a₂ b₂ b₁ t : ℝ) : 0 ≤ windowFn a₁ a₂ b₂ b₁ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem windowFn_le_one (a₁ a₂ b₂ b₁ t : ℝ) : windowFn a₁ a₂ b₂ b₁ t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- **The window is jointly measurable** in the launch parameters and `t` when its ends are. -/
theorem measurable_windowFn {X : Type*} [MeasurableSpace X] {a₁ a₂ b₂ b₁ : X → ℝ}
    (h₁ : Measurable a₁) (h₂ : Measurable a₂) (h₃ : Measurable b₂) (h₄ : Measurable b₁) :
    Measurable fun p : X × ℝ => windowFn (a₁ p.1) (a₂ p.1) (b₂ p.1) (b₁ p.1) p.2 := by
  have hs : Measurable Real.smoothTransition := Real.smoothTransition.continuous.measurable
  unfold windowFn
  refine (hs.comp ?_).mul (hs.comp ?_)
  · exact (measurable_snd.sub (h₁.comp measurable_fst)).div
      ((h₂.comp measurable_fst).sub (h₁.comp measurable_fst))
  · exact ((h₄.comp measurable_fst).sub measurable_snd).div
      ((h₄.comp measurable_fst).sub (h₃.comp measurable_fst))

/-- **The chord identity.** If `F` vanishes on `[a′, b′] \ [a″, b″]`, the windowed integral of `F`
over the
whole line is its integral over `[a′, b′]`. -/
theorem integral_window_eq {a₁ a₂ b₂ b₁ : ℝ} (ha : a₁ < a₂) (hb : b₂ < b₁) {F : ℝ → ℂ}
    (hF : ∀ t ∈ Icc a₁ b₁, t ∉ Icc a₂ b₂ → F t = 0) :
    ∫ t, (windowFn a₁ a₂ b₂ b₁ t : ℂ) * F t = ∫ t in Icc a₁ b₁, F t := by
  rw [← integral_indicator measurableSet_Icc]
  congr 1; funext t
  by_cases h1 : t ∈ Icc a₁ b₁
  · rw [indicator_of_mem h1]
    by_cases h2 : t ∈ Icc a₂ b₂
    · rw [windowFn_eq_one ha hb h2]; simp
    · rw [hF t h1 h2]; simp
  · rw [indicator_of_notMem h1, windowFn_eq_zero ha hb (fun h => h1 (Ioo_subset_Icc_self h))]
    simp

/-- A point with `shellX R z = R² - ‖z‖² < 0` lies outside the closed `R`-ball. -/
theorem lt_norm_of_shellX_neg {R : ℝ} (hR : 0 ≤ R) {z : E3} (h : R ^ 2 - ‖z‖ ^ 2 < 0) :
    R < ‖z‖ := by
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg z]

/-! ## W2: the exits exist -/

/-- **Barrier.** `φ′` cannot fall below a level `c` while `φ″ > 0` wherever `φ′ = c`. -/
theorem deriv_barrier {φ' φ'' : ℝ → ℝ} {c t₀ t : ℝ} (hφ' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hpos : ∀ s, t₀ ≤ s → s ≤ t → φ' s = c → 0 < φ'' s) (h0 : c ≤ φ' t₀) (ht : t₀ ≤ t) :
    c ≤ φ' t := by
  have hcont : ContinuousOn (fun s => -φ' s) (Icc t₀ t) :=
    (continuous_iff_continuousAt.2 fun s => (hφ' s).continuousAt).neg.continuousOn
  have := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => -φ' s) (f' := fun s => -φ'' s)
    (B := fun _ => -c) (B' := fun _ => 0) hcont
    (fun s _ => ((hφ' s).neg).hasDerivWithinAt) (by simpa using h0) continuousOn_const
    (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s hs he => by
      have : φ' s = c := by simpa using he
      have := hpos s hs.1 hs.2.le this
      linarith) ⟨ht, le_rfl⟩
  simpa using this

/-- Linear growth from a derivative floor. -/
theorem lin_lower {φ φ' : ℝ → ℝ} {a t₀ t : ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (hfl : ∀ s, t₀ ≤ s → s ≤ t → a ≤ φ' s) (ht : t₀ ≤ t) :
    φ t₀ + a * (t - t₀) ≤ φ t := by
  have hmono : MonotoneOn (fun s => φ s - a * s) (Icc t₀ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => φ' s - a) (convex_Icc _ _)
      ?_ ?_ ?_
    · exact ((continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt).sub
        (continuous_const.mul continuous_id)).continuousOn
    · intro s _
      exact ((hφ s).sub ((hasDerivAt_id s).const_mul a)).hasDerivWithinAt.congr_deriv (by simp)
    · intro s hs
      rw [interior_Icc] at hs
      have := hfl s hs.1.le hs.2.le
      linarith
  have := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp at this
  linarith

/-- **Exit, real-variable core.** If `φ(0) < hi`, `φ ≥ lo` until `φ` reaches `hi` (the lower
band, asked only on `[0, t]` while `φ < hi` there, so nothing is assumed after the exit), and
`φ″ ≥ m > 0` wherever `lo ≤ φ ≤ hi` and `|φ′| ≤ δ`, then `φ` reaches `hi` at a first time `T > 0`,
with `φ′(T) > 0`. -/
theorem exit_fwd {φ φ' φ'' : ℝ → ℝ} {lo hi δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (h0 : φ 0 < hi)
    (hband : ∀ t, 0 ≤ t → (∀ s, 0 ≤ s → s ≤ t → φ s < hi) → lo ≤ φ t)
    (hconv : ∀ t, lo ≤ φ t → φ t ≤ hi → |φ' t| ≤ δ → m ≤ φ'' t) :
    ∃ T, 0 < T ∧ φ T = hi ∧ (∀ t, 0 ≤ t → t < T → φ t < hi) ∧ 0 < φ' T := by
  have hlo0 : lo ≤ φ 0 := hband 0 le_rfl fun s hs hs' => by rw [le_antisymm hs' hs]; exact h0
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt
  -- Step 1: the curve reaches `hi`
  have hex : ∃ t, 0 ≤ t ∧ hi ≤ φ t := by
    by_contra hne
    push Not at hne
    have hin : ∀ t, 0 ≤ t → lo ≤ φ t ∧ φ t ≤ hi := fun t ht =>
      ⟨hband t ht (fun s hs _ => hne s hs), (hne t ht).le⟩
    have hpos : ∀ c, |c| ≤ δ → ∀ s, 0 ≤ s → φ' s = c → 0 < φ'' s := by
      intro c hc s hs he
      have := hconv s (hin s hs).1 (hin s hs).2 (by rw [he]; exact hc)
      linarith
    by_cases hA : ∃ t₁, 0 ≤ t₁ ∧ δ ≤ φ' t₁
    · obtain ⟨t₁, ht₁, hd⟩ := hA
      have hfl : ∀ s, t₁ ≤ s → δ ≤ φ' s := fun s hs =>
        deriv_barrier hφ' (fun u hu _ he => hpos δ (by rw [abs_of_pos hδ]) u (ht₁.trans hu) he)
          hd hs
      set t := t₁ + (hi - φ t₁) / δ + 1
      have hle : t₁ ≤ t := by
        have : 0 ≤ (hi - φ t₁) / δ := div_nonneg (by linarith [(hin t₁ ht₁).2]) hδ.le
        simp only [t]; linarith
      have := lin_lower hφ (fun s hs _ => hfl s hs) hle
      have e : δ * (t - t₁) = (hi - φ t₁) + δ := by
        simp only [t]; field_simp; ring
      have := hne t (ht₁.trans hle)
      nlinarith
    · push Not at hA
      by_cases hB : ∃ t₀, 0 ≤ t₀ ∧ -δ ≤ φ' t₀
      · obtain ⟨t₀, ht₀, hd⟩ := hB
        have hfl : ∀ s, t₀ ≤ s → -δ ≤ φ' s := fun s hs =>
          deriv_barrier hφ' (fun u hu _ he => hpos (-δ) (by rw [abs_neg, abs_of_pos hδ]) u
            (ht₀.trans hu) he) hd hs
        have hfl2 : ∀ s, t₀ ≤ s → m ≤ φ'' s := fun s hs => by
          have h1 := hfl s hs; have h2 := hA s (ht₀.trans hs)
          exact hconv s (hin s (ht₀.trans hs)).1 (hin s (ht₀.trans hs)).2
            (abs_le.2 ⟨h1, h2.le⟩)
        set t := t₀ + 2 * δ / m
        have hle : t₀ ≤ t := by
          have : 0 ≤ 2 * δ / m := by positivity
          simp only [t]; linarith
        have := lin_lower hφ' (fun s hs _ => hfl2 s hs) hle
        have e : m * (t - t₀) = 2 * δ := by simp only [t]; field_simp; ring
        have := hA t (ht₀.trans hle)
        linarith
      · push Not at hB
        set t := (φ 0 - lo) / δ + 1
        have ht : 0 ≤ t := by
          have : 0 ≤ (φ 0 - lo) / δ := div_nonneg (by linarith) hδ.le
          simp only [t]; linarith
        have hneg : ∀ s, HasDerivAt (fun u => -φ u) (-φ' s) s := fun s => (hφ s).neg
        have := lin_lower (φ := fun u => -φ u) hneg
          (fun s hs _ => by have := hB s hs; linarith) ht (a := δ)
        have e : δ * (t - 0) = (φ 0 - lo) + δ := by simp only [t]; field_simp; ring
        have := (hin t ht).1
        nlinarith
  -- Step 2: the first time
  set S := {t : ℝ | 0 ≤ t ∧ hi ≤ φ t}
  have hSc : IsClosed S := isClosed_le continuous_const continuous_id |>.inter
    (isClosed_le continuous_const hcont)
  have hSne : S.Nonempty := hex
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1⟩
  set T := sInf S
  have hT : T ∈ S := hSc.csInf_mem hSne hSb
  have hbefore : ∀ t, 0 ≤ t → t < T → φ t < hi := by
    intro t ht htT
    by_contra h
    push Not at h
    exact absurd (csInf_le hSb ⟨ht, h⟩) (not_le.2 htT)
  have hT0 : 0 < T := by
    rcases hT.1.lt_or_eq with h | h
    · exact h
    · exfalso; have := hT.2; rw [← h] at this; linarith
  have hTeq : φ T = hi := by
    obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc hT.1 hcont.continuousOn ⟨h0.le, hT.2⟩
    have : T ≤ s := csInf_le hSb ⟨hs.1, hseq.ge⟩
    rw [le_antisymm hs.2 this] at hseq
    exact hseq
  refine ⟨T, hT0, hTeq, hbefore, ?_⟩
  -- Step 3: `φ' T > 0`
  have hnear : ∀ᶠ t in 𝓝[<] (0 : ℝ), -T < t := by
    filter_upwards [Ioo_mem_nhdsLT (show -T < 0 by linarith)] with t ht using ht.1
  have hge : 0 ≤ φ' T := by
    have hlim := (hφ T).tendsto_slope_zero_left
    refine ge_of_tendsto hlim ?_
    filter_upwards [hnear, self_mem_nhdsWithin] with t ht ht0
    have hlt : φ (T + t) < hi := hbefore _ (by linarith) (by simp at ht0; linarith)
    simp only [smul_eq_mul]
    have : t < 0 := ht0
    have := inv_lt_zero.2 this
    nlinarith
  rcases hge.lt_or_eq with h | h
  · exact h
  · exfalso
    have hpp : m ≤ φ'' T :=
      hconv T (by linarith) (by rw [hTeq]) (by rw [← h, abs_zero]; exact hδ.le)
    have hlim := (hφ' T).tendsto_slope_zero_left
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ • (φ' (T + t) - φ' T) :=
      hlim.eventually (lt_mem_nhds (by linarith))
    obtain ⟨ε, hε, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hev.and hnear)
    have hε0 : ε < 0 := hε
    set t := max (ε / 2) (-T / 2)
    have htε : ε < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht0 : t < 0 := max_lt (by linarith) (by linarith)
    have htT : -T < t := lt_of_lt_of_le (show -T < -T / 2 by linarith) (le_max_right _ _)
    have hneg : ∀ s, T + t ≤ s → s ≤ T → φ' s ≤ 0 := by
      intro s hs1 hs2
      rcases hs2.lt_or_eq with hs2 | hs2
      · have hm : s - T ∈ Ioo ε 0 := ⟨by linarith, by linarith⟩
        have h1 := (hsub hm).1
        simp only [smul_eq_mul, add_sub_cancel] at h1
        have : (s - T)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
        rw [← h] at h1
        nlinarith
      · rw [hs2, ← h]
    have hnegd : ∀ s, HasDerivAt (fun u => -φ u) (-φ' s) s := fun s => (hφ s).neg
    have := lin_lower (φ := fun u => -φ u) hnegd (a := 0)
      (fun s hs1 hs2 => by have := hneg s hs1 hs2; linarith) (show T + t ≤ T by linarith)
    have hlt : φ (T + t) < hi := hbefore _ (by linarith) (by linarith)
    simp only [zero_mul, add_zero] at this
    linarith


/-- **W2: convex spheres give the exit.** With the convex extension's band inequality
`κ‖γ′‖² - C₁⟪γ, γ′⟫² ≤ ‖γ′‖² + ⟪γ, γ″⟫` (`= sphereForm G γ γ′` along a `G`-geodesic) and a
speed floor on `τlo ≤ ‖γ‖ ≤ R₁`, and the lower band, a curve starting inside the sphere of radius
`R₁` reaches it at a first
time `T > 0`, transversally. -/
theorem exit_of_sphereForm {γ γ' γ'' : ℝ → E3} {τlo R₁ κ C₁ v₀ : ℝ} (hτ : 0 ≤ τlo)
    (hR₁ : 0 < R₁) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hv₀ : 0 < v₀)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hform : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ →
      κ * ‖γ' t‖ ^ 2 - C₁ * inner ℝ (γ t) (γ' t) ^ 2 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hspeed : ∀ t, τlo ≤ ‖γ t‖ → ‖γ t‖ ≤ R₁ → v₀ ≤ ‖γ' t‖)
    (h0 : ‖γ 0‖ < R₁)
    (hband : ∀ t, 0 ≤ t → (∀ s, 0 ≤ s → s ≤ t → ‖γ s‖ < R₁) → τlo ≤ ‖γ t‖) :
    ∃ T, 0 < T ∧ ‖γ T‖ = R₁ ∧ (∀ t, 0 ≤ t → t < T → ‖γ t‖ < R₁) ∧
      0 < inner ℝ (γ T) (γ' T) := by
  set e := κ * v₀ ^ 2 / (2 * (C₁ + 1)) with he
  have he0 : 0 < e := by positivity
  have hφ : ∀ t, HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) t :=
    fun t => (hγ t).norm_sq
  have hφ' : ∀ t, HasDerivAt (fun s => 2 * inner ℝ (γ s) (γ' s))
      (2 * (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))) t := by
    intro t
    have := ((hγ t).inner ℝ (hγ' t)).const_mul 2
    convert this using 1
    rw [real_inner_self_eq_norm_sq]; ring
  have hsq_lt : ∀ t, ‖γ t‖ ^ 2 < R₁ ^ 2 ↔ ‖γ t‖ < R₁ := fun t =>
    pow_lt_pow_iff_left₀ (norm_nonneg _) hR₁.le (by norm_num)
  have hsq_le : ∀ t, τlo ^ 2 ≤ ‖γ t‖ ^ 2 ↔ τlo ≤ ‖γ t‖ := fun t =>
    pow_le_pow_iff_left₀ hτ (norm_nonneg _) (by norm_num)
  have hsq_le' : ∀ t, ‖γ t‖ ^ 2 ≤ R₁ ^ 2 ↔ ‖γ t‖ ≤ R₁ := fun t =>
    pow_le_pow_iff_left₀ (norm_nonneg _) hR₁.le (by norm_num)
  obtain ⟨T, hT0, hTe, hbef, hTd⟩ := exit_fwd (φ := fun s => ‖γ s‖ ^ 2) (lo := τlo ^ 2)
    (hi := R₁ ^ 2) (δ := 2 * √e) (m := κ * v₀ ^ 2) (by positivity) (by positivity) hφ hφ'
    ((hsq_lt 0).2 h0)
    (fun t ht hlt => (hsq_le t).2 (hband t ht fun s hs hs' => (hsq_lt s).1 (hlt s hs hs')))
    (fun t hlo hhi hd => by
      have hlo' := (hsq_le t).1 hlo
      have hhi' := (hsq_le' t).1 hhi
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
      nlinarith)
  refine ⟨T, hT0, ?_, fun t ht htT => (hsq_lt t).1 (hbef t ht htT), by linarith⟩
  have : ‖γ T‖ ^ 2 = R₁ ^ 2 := hTe
  exact (pow_left_inj₀ (norm_nonneg _) hR₁.le (by norm_num : (2:ℕ) ≠ 0)).1 this

end MathlibExt.Analysis.Scattering.ShellChordWindow3D
