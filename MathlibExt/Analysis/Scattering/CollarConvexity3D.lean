/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchStayPositive3D

/-!
# Convexity of the boundary function along a curve on the collar (tensor rigidity, K2B-5)

Shared real-variable step for the far launch part of K2B-5 (K5b far) and part (a) of NoReentry
(`end/RULING_BDRY_NOREENTRY.md` §2). Along a curve, `X(s)` is the boundary function at the
curve point; strict convexity of the collar (CHART_CLASS `κ_min`) gives a second-derivative bound
`X″ ≥ m > 0` (inside, convex form) or `X″ ≤ -m` (outside, concave form).

## Main results

* Far launch part (`X″ ≥ m`, `X(0) = x > 0`):
  - `shallow_vel_sq_le`: a launch kept by the cut weight (`x μ² < 3κ`, bend `κ' ≥ 3κ/4`) has
    `X′(0)² ≤ 2 m x` in the chart parametrization (`X′(0) = c x² μ`, `m = 2 c² x² κ'`);
  - `doubles_of_far`: `X(s) ≥ x + v s + m s²/2`, `v² ≤ 2 m x` and `m s² ≥ 16 x` give `X(s) ≥ 2x`;
  - `far_conj_le`: hence the conjugation `e^{-F(1/x - 1/X(s))} ≤ e^{-F/(2x)}`.
  Only `m` (i.e. `κ_min`) enters: in Euclidean time `m ~ κ_min`, and the far cut `|s| ≥ ρ` lies
  beyond `4 √(x/m)` once `x ≤ m ρ² / 16`, a collar-width (`δ₀`) condition.
* NoReentry (a) (`X″ ≤ -m` wherever `L < X < 0`, i.e. on the outer collar):
  - `stays_out`: from `X(0) < 0`, `X′(0) ≤ 0`, as long as the curve stays in `{X > L}`,
    `X(t) ≤ X(0) + X′(0) t - m t²/2 < 0` (no return to `M = {X ≥ 0}` through the collar);
  - `entry_transversal`: `X(0) = 0`, `X(h) ≥ 0`, `X″ ≤ -m` on `[0, h]` give `X′(0) ≥ m h / 2`;
    `entry_transversal_pos` (`m > 0` gives `X′(0) > 0`); `exit_transversal` is the time-reversed
    form (`X′(0) ≤ -m h / 2`).
* Control `flat_tangent`: with `m = 0` (a flat collar) the zero function is a tangent entry,
  `X′(0) = 0`, so `entry_transversal` has no strict content without `κ_min > 0`.

* NoReentry (b), in the ball form of #1725's `ChordWindow`:
  - `stays_outside_fwd`, `outside_off_window`: `φ″ ≥ 0` wherever `φ > L` and an outgoing time
    with `φ > c ≥ L` keep `φ > c` for all later times (and backward from an incoming time);
  - `chordWindow_of_radial_convex`: with `‖γ′‖² + ⟪γ, γ″⟫ ≥ 0` wherever `‖γ‖ > r` (`r ≤ R`) and
    times `a ≤ b` outside the closed `R`-ball, incoming at `a` and outgoing at `b`, the curve is
    outside `ball 0 R` off `[a, b]`: exactly the body of `ChordWindow`.
  - control `reentry_without_convexity`.
* NoReentry (b) as RULED (plan owner 21:30Z, radial continuation): `radialExt` (the curve on
  `[t₋, t₊]`, outward radial rays outside), `radialExt_of_mem`, `chordWindow_radialExt` (a chord
  window `[a, b] ⊇ [t₋, t₊]` for every `R`), control `incoming_ray_reenters`. It needs `M`
  radial in the shell chart (so that the rays stay outside `M`), which is the caller's.

## Scope
The `X″` and radial-convexity bounds are hypotheses. Their suppliers: K2B-4's `X″` bound (chart
class `κ_min`) on the collar, `IsUnitShellGeodesic3D.second_deriv_ge` on the shell, and `γ″ = 0`
where the metric is Euclidean. Whether the blend region between them keeps
`‖γ′‖² + ⟪γ, γ″⟫ ≥ 0` is NOT checked here, and neither is the existence of the times `a, b`
(non-trapping: the curve leaves the ball both ways).

No mathematical novelty is claimed.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CollarConvexity3D

open Real Set
open MathlibExt.Analysis.Scattering.LaunchStayPositive3D (taylor_right)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Far launch part -/

/-- **A weighted launch is shallow in `X`.** With `X′(0) = c x² μ`, `m = 2 c² x² κ'`, `x μ² < 3κ`
and `κ' ≥ 3κ/4`: `X′(0)² ≤ 2 m x`. -/
theorem shallow_vel_sq_le {c x μ κ κ' : ℝ} (hx : 0 < x) (hshallow : x * μ ^ 2 < 3 * κ)
    (hκ' : 3 * κ / 4 ≤ κ') : (c * x ^ 2 * μ) ^ 2 ≤ 2 * (2 * c ^ 2 * x ^ 2 * κ') * x := by
  have h1 : (c * x ^ 2 * μ) ^ 2 = c ^ 2 * x ^ 3 * (x * μ ^ 2) := by ring
  have h2 : 2 * (2 * c ^ 2 * x ^ 2 * κ') * x = c ^ 2 * x ^ 3 * (4 * κ') := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Far times double the boundary value.** If `X(s) ≥ x + v s + m s²/2` with `v² ≤ 2 m x` and
`m s² ≥ 16 x` (`x ≥ 0`), then `X(s) ≥ 2x`. -/
theorem doubles_of_far {x v m s Xs : ℝ} (hx : 0 ≤ x) (hv : v ^ 2 ≤ 2 * m * x)
    (hfar : 16 * x ≤ m * s ^ 2) (hX : x + v * s + m / 2 * s ^ 2 ≤ Xs) : 2 * x ≤ Xs := by
  set q := m * s ^ 2
  set a := |v * s|
  have ha : 0 ≤ a := abs_nonneg _
  have ha2 : a ^ 2 ≤ 2 * x * q := by
    simp only [a, q]; rw [sq_abs, mul_pow]; nlinarith [sq_nonneg s]
  have hb : 0 ≤ q / 2 - x := by linarith
  have hsq : 2 * x * q ≤ (q / 2 - x) ^ 2 := by nlinarith
  have hale : a ≤ q / 2 - x := by nlinarith
  have : -a ≤ v * s := neg_abs_le _
  have e : m / 2 * s ^ 2 = q / 2 := by simp only [q]; ring
  linarith

/-- **The far conjugation is small.** With `X(s) ≥ 2x > 0` (`doubles_of_far`), the conjugation
factor `e^{-F(1/x - 1/X(s))}` (the `1/x` chart's `e^{F(X_chart(γ s) - X_chart(z))}`) is at most
`e^{-F/(2x)}`, for `F ≥ 0`. -/
theorem far_conj_le {F x Xs : ℝ} (hF : 0 ≤ F) (hx : 0 < x) (h2 : 2 * x ≤ Xs) :
    exp (-F * (1 / x - 1 / Xs)) ≤ exp (-F / (2 * x)) := by
  have hXs : 0 < Xs := by linarith
  have h : 1 / (2 * x) ≤ 1 / x - 1 / Xs := by
    have : 1 / Xs ≤ 1 / (2 * x) := one_div_le_one_div_of_le (by positivity) h2
    have e : 1 / x = 1 / (2 * x) + 1 / (2 * x) := by field_simp; ring
    linarith
  refine exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left h hF
  rw [neg_div, neg_mul]
  have e : F / (2 * x) = F * (1 / (2 * x)) := by ring
  linarith

/-! ## NoReentry (a): the outer collar -/

/-- **Concave Taylor bound on `[0, T]`.** If `X″ ≤ -m` on `(0, T)`, then
`X(t) ≤ X(0) + X′(0) t - m t²/2` on `[0, T]`. -/
theorem taylor_right_upper {X X' X'' : ℝ → ℝ} {T m : ℝ}
    (hX : ∀ s ∈ Icc 0 T, HasDerivAt X (X' s) s)
    (hX' : ∀ s ∈ Icc 0 T, HasDerivAt X' (X'' s) s)
    (hm : ∀ s ∈ Ioo 0 T, X'' s ≤ -m) :
    ∀ s ∈ Icc 0 T, X s ≤ X 0 + X' 0 * s - m / 2 * s ^ 2 := by
  intro s hs
  have := taylor_right (X := fun t => -X t) (X' := fun t => -X' t) (X'' := fun t => -X'' t)
    (m := m) (fun t ht => (hX t ht).neg) (fun t ht => (hX' t ht).neg)
    (fun t ht => by linarith [hm t ht]) s hs
  linarith

/-- **NoReentry (a): a curve leaving `M` through the outer collar does not come back.** If
`X(0) < 0`, `X′(0) ≤ 0` and `X″ ≤ -m` wherever `L < X < 0` (the outer collar), then for every
`t ∈ [0, T]` such that the curve stays in `{X > L}` on `[0, t]`,
`X(t) ≤ X(0) + X′(0) t - m t²/2`; in particular `X(t) < 0`. -/
theorem stays_out {X X' X'' : ℝ → ℝ} {T m L : ℝ} (hm : 0 ≤ m)
    (hX : ∀ s ∈ Icc 0 T, HasDerivAt X (X' s) s)
    (hX' : ∀ s ∈ Icc 0 T, HasDerivAt X' (X'' s) s)
    (hconc : ∀ s ∈ Icc 0 T, L < X s → X s < 0 → X'' s ≤ -m)
    (hX0 : X 0 < 0) (hv : X' 0 ≤ 0) :
    ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, L < X s) →
      X t ≤ X 0 + X' 0 * t - m / 2 * t ^ 2 ∧ X t < 0 := by
  intro t ht hL
  -- first: `X < 0` on `[0, t]`, by continuation from the first non-negative time
  have hneg : ∀ s ∈ Icc 0 t, X s < 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨s₀, hs₀, hXs₀⟩ := hc
    have hcont : ContinuousOn X (Icc 0 s₀) := fun u hu =>
      (hX u ⟨hu.1, hu.2.trans (hs₀.2.trans ht.2)⟩).continuousAt.continuousWithinAt
    set Z := Icc 0 s₀ ∩ X ⁻¹' Ici 0 with hZ
    have hcl : IsClosed Z := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hne : Z.Nonempty := ⟨s₀, ⟨hs₀.1, le_rfl⟩, hXs₀⟩
    have hbdd : BddBelow Z := ⟨0, fun u hu => hu.1.1⟩
    set σ := sInf Z
    have hσ : σ ∈ Z := hcl.csInf_mem hne hbdd
    have hσt : σ ≤ t := hσ.1.2.trans hs₀.2
    have hσT : σ ≤ T := hσt.trans ht.2
    have hbefore : ∀ u ∈ Ico 0 σ, X u < 0 := by
      intro u hu
      by_contra h
      have : u ∈ Z := ⟨⟨hu.1, hu.2.le.trans hσ.1.2⟩, Set.mem_Ici.2 (not_lt.1 h)⟩
      exact absurd (csInf_le hbdd this) (not_le.2 hu.2)
    have htay := taylor_right_upper (T := σ) (m := m)
      (fun u h => hX u ⟨h.1, h.2.trans hσT⟩) (fun u h => hX' u ⟨h.1, h.2.trans hσT⟩)
      (fun u h => hconc u ⟨h.1.le, h.2.le.trans hσT⟩ (hL u ⟨h.1.le, h.2.le.trans hσt⟩)
        (hbefore u ⟨h.1.le, h.2⟩)) σ ⟨hσ.1.1, le_rfl⟩
    have hXσ : 0 ≤ X σ := hσ.2
    have : X' 0 * σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv hσ.1.1
    nlinarith [sq_nonneg σ]
  have htay := taylor_right_upper (T := t) (m := m)
    (fun u h => hX u ⟨h.1, h.2.trans ht.2⟩) (fun u h => hX' u ⟨h.1, h.2.trans ht.2⟩)
    (fun u h => hconc u ⟨h.1.le, h.2.le.trans ht.2⟩ (hL u ⟨h.1.le, h.2.le⟩)
      (hneg u ⟨h.1.le, h.2.le⟩)) t ⟨ht.1, le_rfl⟩
  exact ⟨htay, hneg t ⟨ht.1, le_rfl⟩⟩

/-- **NoReentry (a): entry into `M` is transversal.** If `X(0) = 0`, `X(h) ≥ 0` for some `h > 0`
and `X″ ≤ -m` on `(0, h)`, then `X′(0) ≥ m h / 2`; with `m > 0` the entry velocity is positive. -/
theorem entry_transversal {X X' X'' : ℝ → ℝ} {h m : ℝ} (hh : 0 < h)
    (hX : ∀ s ∈ Icc 0 h, HasDerivAt X (X' s) s)
    (hX' : ∀ s ∈ Icc 0 h, HasDerivAt X' (X'' s) s)
    (hm : ∀ s ∈ Ioo 0 h, X'' s ≤ -m) (hX0 : X 0 = 0) (hXh : 0 ≤ X h) :
    m * h / 2 ≤ X' 0 := by
  have := taylor_right_upper hX hX' hm h ⟨hh.le, le_rfl⟩
  rw [hX0] at this
  have h2 : m * h / 2 * h ≤ X' 0 * h := by nlinarith
  exact le_of_mul_le_mul_right h2 hh

/-- **Strict entry**: with `m > 0` (`κ_min > 0`) the entry velocity is positive. -/
theorem entry_transversal_pos {X X' X'' : ℝ → ℝ} {h m : ℝ} (hh : 0 < h) (hm0 : 0 < m)
    (hX : ∀ s ∈ Icc 0 h, HasDerivAt X (X' s) s)
    (hX' : ∀ s ∈ Icc 0 h, HasDerivAt X' (X'' s) s)
    (hm : ∀ s ∈ Ioo 0 h, X'' s ≤ -m) (hX0 : X 0 = 0) (hXh : 0 ≤ X h) : 0 < X' 0 :=
  (by positivity : 0 < m * h / 2).trans_le (entry_transversal hh hX hX' hm hX0 hXh)

/-- **NoReentry (a): exit from `M` is transversal** (time-reversed `entry_transversal`): if
`X(0) = 0`, `X(-h) ≥ 0` for some `h > 0` and `X″ ≤ -m` on `(-h, 0)`, then `X′(0) ≤ -m h / 2`. -/
theorem exit_transversal {X X' X'' : ℝ → ℝ} {h m : ℝ} (hh : 0 < h)
    (hX : ∀ s ∈ Icc (-h) 0, HasDerivAt X (X' s) s)
    (hX' : ∀ s ∈ Icc (-h) 0, HasDerivAt X' (X'' s) s)
    (hm : ∀ s ∈ Ioo (-h) 0, X'' s ≤ -m) (hX0 : X 0 = 0) (hXh : 0 ≤ X (-h)) :
    X' 0 ≤ -(m * h / 2) := by
  have hmem : ∀ s ∈ Icc 0 h, -s ∈ Icc (-h) 0 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have := entry_transversal (X := fun s => X (-s)) (X' := fun s => -X' (-s))
    (X'' := fun s => X'' (-s)) hh
    (fun s hs => by
      have := (hX (-s) (hmem s hs)).comp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using this)
    (fun s hs => by
      have := ((hX' (-s) (hmem s hs)).comp s (hasDerivAt_neg s)).fun_neg
      simpa [Function.comp_def] using this)
    (fun s hs => hm (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (by simpa using hX0)
    (by simpa using hXh)
  simp only [neg_zero] at this
  linarith

/-! ## Control -/

/-- **Control: a flat collar (`m = 0`) admits a tangent entry.** The zero function has
`X(0) = 0`, `X(1) ≥ 0`, `X″ = 0 ≤ -0`, and `X′(0) = 0`: so no positive lower bound on the entry
velocity holds without `m > 0` (`κ_min > 0`). -/
theorem flat_tangent :
    ¬ ∀ X X' X'' : ℝ → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt X (X' s) s) →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt X' (X'' s) s) → (∀ s ∈ Ioo (0 : ℝ) 1, X'' s ≤ -0) →
      X 0 = 0 → 0 ≤ X 1 → 0 < X' 0 := by
  intro h
  have := h (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun s _ => hasDerivAt_const s 0)
    (fun s _ => hasDerivAt_const s 0) (fun _ _ => by norm_num) rfl le_rfl
  exact lt_irrefl 0 this

/-! ## NoReentry (b): chord windows from radial convexity outside a sphere -/

/-- **Forward: an outgoing curve stays out.** If `φ″ ≥ 0` wherever `φ > L` on `[0, T]`,
`φ(0) > c ≥ L` and `φ′(0) ≥ 0`, then `φ ≥ φ(0)` on `[0, T]`. -/
theorem stays_outside_fwd {φ φ' φ'' : ℝ → ℝ} {T c L : ℝ} (hLc : L ≤ c)
    (hX : ∀ s ∈ Icc 0 T, HasDerivAt φ (φ' s) s)
    (hX' : ∀ s ∈ Icc 0 T, HasDerivAt φ' (φ'' s) s)
    (hconv : ∀ s ∈ Icc 0 T, L < φ s → 0 ≤ φ'' s) (h0 : c < φ 0) (hv : 0 ≤ φ' 0) :
    ∀ t ∈ Icc 0 T, φ 0 ≤ φ t := by
  have hpos : ∀ s ∈ Icc 0 T, L < φ s := by
    by_contra hc
    push Not at hc
    obtain ⟨s₀, hs₀, hXs₀⟩ := hc
    have hcont : ContinuousOn φ (Icc 0 s₀) := fun u hu =>
      (hX u ⟨hu.1, hu.2.trans hs₀.2⟩).continuousAt.continuousWithinAt
    set Z := Icc 0 s₀ ∩ φ ⁻¹' Iic L with hZ
    have hcl : IsClosed Z := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hne : Z.Nonempty := ⟨s₀, ⟨hs₀.1, le_rfl⟩, hXs₀⟩
    have hbdd : BddBelow Z := ⟨0, fun u hu => hu.1.1⟩
    set σ := sInf Z
    have hσ : σ ∈ Z := hcl.csInf_mem hne hbdd
    have hσT : σ ≤ T := hσ.1.2.trans hs₀.2
    have hbefore : ∀ u ∈ Ico 0 σ, L < φ u := by
      intro u hu
      by_contra h
      have : u ∈ Z := ⟨⟨hu.1, hu.2.le.trans hσ.1.2⟩, Set.mem_Iic.2 (not_lt.1 h)⟩
      exact absurd (csInf_le hbdd this) (not_le.2 hu.2)
    have htay := taylor_right (T := σ) (m := 0)
      (fun u h => hX u ⟨h.1, h.2.trans hσT⟩) (fun u h => hX' u ⟨h.1, h.2.trans hσT⟩)
      (fun u h => hconv u ⟨h.1.le, h.2.le.trans hσT⟩ (hbefore u ⟨h.1.le, h.2⟩)) σ
      ⟨hσ.1.1, le_rfl⟩
    have hXσ : φ σ ≤ L := hσ.2
    have : 0 ≤ φ' 0 * σ := mul_nonneg hv hσ.1.1
    nlinarith
  intro t ht
  have htay := taylor_right (T := T) (m := 0) hX hX'
    (fun u h => hconv u ⟨h.1.le, h.2.le⟩ (hpos u ⟨h.1.le, h.2.le⟩)) t ht
  have : 0 ≤ φ' 0 * t := mul_nonneg hv ht.1
  nlinarith

/-- **Off a window the curve is out, in real form.** For `φ : ℝ → ℝ` twice differentiable with
`φ″ ≥ 0` wherever `φ > L`, and times `a ≤ b` with `φ(a), φ(b) > c ≥ L`, `φ′(a) ≤ 0 ≤ φ′(b)`
(incoming at `a`, outgoing at `b`): `φ > c` at every `t ∉ [a, b]`. -/
theorem outside_off_window {φ φ' φ'' : ℝ → ℝ} {a b c L : ℝ} (hLc : L ≤ c)
    (hX : ∀ s, HasDerivAt φ (φ' s) s) (hX' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hconv : ∀ s, L < φ s → 0 ≤ φ'' s) (ha : c < φ a) (hb : c < φ b)
    (hva : φ' a ≤ 0) (hvb : 0 ≤ φ' b) : ∀ t ∉ Icc a b, c < φ t := by
  intro t ht
  rcases not_and_or.1 ht with h | h
  · -- `t < a`: run backward from `a`
    push Not at h
    have := stays_outside_fwd (φ := fun s => φ (a - s)) (φ' := fun s => -φ' (a - s))
      (φ'' := fun s => φ'' (a - s)) (T := a - t) hLc
      (fun s _ => by
        have := (hX (a - s)).comp s ((hasDerivAt_id s).const_sub a)
        simpa [Function.comp_def] using this)
      (fun s _ => by
        have := ((hX' (a - s)).comp s ((hasDerivAt_id s).const_sub a)).fun_neg
        simpa [Function.comp_def] using this)
      (fun s _ h => hconv _ h) (by simpa using ha) (by simpa using hva) (a - t)
      ⟨by linarith, le_rfl⟩
    simp only [sub_zero, sub_sub_cancel] at this
    linarith
  · push Not at h
    have := stays_outside_fwd (φ := fun s => φ (b + s)) (φ' := fun s => φ' (b + s))
      (φ'' := fun s => φ'' (b + s)) (T := t - b) hLc
      (fun s _ => by
        have := (hX (b + s)).comp s ((hasDerivAt_id s).const_add b)
        simpa [Function.comp_def] using this)
      (fun s _ => by
        have := (hX' (b + s)).comp s ((hasDerivAt_id s).const_add b)
        simpa [Function.comp_def] using this)
      (fun s _ h => hconv _ h) (by simpa using hb) (by simpa using hvb) (t - b)
      ⟨by linarith, le_rfl⟩
    simp only [add_zero, add_sub_cancel] at this
    linarith

/-- **ChordWindow from radial convexity** (the body of `GlobalTensorRigidity3D.ChordWindow`,
#1725). Let `γ : ℝ → E3` have velocity `γ'` and acceleration `γ''`, and suppose
`‖γ'‖² + ⟪γ, γ''⟫ ≥ 0` wherever `‖γ‖ > r` with `r ≤ R` (radial convexity outside the sphere
of radius `r`: automatic where the metric is Euclidean, `γ'' = 0`, and given on the shell collar by
`IsUnitShellGeodesic3D.second_deriv_ge`). If at times `a ≤ b` the curve is outside the closed ball
of radius `R`, incoming at `a` (`⟪γ a, γ' a⟫ ≤ 0`) and outgoing at `b` (`⟪γ b, γ' b⟫ ≥ 0`), then
`a, b` witness the chord window: off `[a, b]` the curve is outside `ball 0 R`. -/
theorem chordWindow_of_radial_convex {γ γ' γ'' : ℝ → E3} {r R a b : ℝ} (hr : 0 ≤ r)
    (hrR : r ≤ R) (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hconv : ∀ t, r < ‖γ t‖ → 0 ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t))
    (hab : a ≤ b) (ha : R < ‖γ a‖) (hb : R < ‖γ b‖)
    (hva : inner ℝ (γ a) (γ' a) ≤ 0) (hvb : 0 ≤ inner ℝ (γ b) (γ' b)) :
    ∃ a b, a ≤ b ∧ R < ‖γ a‖ ∧ R < ‖γ b‖ ∧ ∀ t ∉ Icc a b, γ t ∉ Metric.ball 0 R := by
  refine ⟨a, b, hab, ha, hb, fun t ht => ?_⟩
  have hR : 0 ≤ R := hr.trans hrR
  have hd : ∀ u, HasDerivAt (fun t => ‖γ t‖ ^ 2 / 2) (inner ℝ (γ u) (γ' u)) u := by
    intro u
    have := ((hγ u).norm_sq).div_const 2
    convert this using 1; rw [real_inner_comm]; ring
  have hd' : ∀ u, HasDerivAt (fun t => inner ℝ (γ t) (γ' t))
      (‖γ' u‖ ^ 2 + inner ℝ (γ u) (γ'' u)) u := by
    intro u
    have := (hγ u).inner ℝ (hγ' u)
    convert this using 1; rw [real_inner_self_eq_norm_sq]; ring
  have hsq : ∀ {u v : ℝ}, 0 ≤ u → (u < ‖γ v‖ ↔ u ^ 2 / 2 < ‖γ v‖ ^ 2 / 2) := by
    intro u v hu
    constructor
    · intro h; have := pow_lt_pow_left₀ h hu (by norm_num : (2 : ℕ) ≠ 0); linarith
    · intro h
      by_contra hc; push Not at hc
      have := pow_le_pow_left₀ (norm_nonneg _) hc 2; linarith
  have := outside_off_window (φ := fun t => ‖γ t‖ ^ 2 / 2) (L := r ^ 2 / 2) (c := R ^ 2 / 2)
    (by have := pow_le_pow_left₀ hr hrR 2; linarith) hd hd'
    (fun s h => hconv s ((hsq hr).2 h)) ((hsq hR).1 ha) ((hsq hR).1 hb) hva hvb t ht
  rw [Metric.mem_ball, dist_zero_right, not_lt]
  exact ((hsq hR).2 this).le

/-- **Control: without convexity a curve re-enters.** Dropping `φ″ ≥ 0`, the conclusion of
`outside_off_window` fails: `φ = cos` has `φ(0) = 1 > 0`, `φ′(0) = 0` (both incoming and outgoing
at the one-point window `[0, 0]`), yet `φ(π) = -1 < 0`. -/
theorem reentry_without_convexity :
    ¬ ∀ φ φ' : ℝ → ℝ, (∀ s, HasDerivAt φ (φ' s) s) → 0 < φ 0 → φ' 0 ≤ 0 → 0 ≤ φ' 0 →
      ∀ t ∉ Icc (0 : ℝ) 0, 0 < φ t := by
  intro h
  have := h Real.cos (fun s => -Real.sin s) (fun s => Real.hasDerivAt_cos s) (by simp)
    (by simp) (by simp) π (fun hm => by linarith [hm.2, Real.pi_pos])
  rw [Real.cos_pi] at this; norm_num at this

/-! ## NoReentry (b), ruled form: radial continuation off the window (plan owner 21:30Z) -/

/-- **The radial continuation of a curve off `[tl, tr]`.** On `[tl, tr]` it is `c`; after `tr` it
is the outward radial ray `c(tr) · (1 + (t - tr))`, before `tl` the ray `c(tl) · (1 + (tl - t))`.
(`tr` is the first time after the outgoing exit from `M` at which `c` leaves the collar
`{x > -x_ext/2}`, `tl` the same backwards; on `[tl, tr]` `c` is the `G`-geodesic.) -/
def radialExt (c : ℝ → E3) (tl tr : ℝ) (t : ℝ) : E3 :=
  if t < tl then (1 + (tl - t)) • c tl else if tr < t then (1 + (t - tr)) • c tr else c t

theorem radialExt_of_mem {c : ℝ → E3} {tl tr t : ℝ} (ht : t ∈ Icc tl tr) :
    radialExt c tl tr t = c t := by
  simp [radialExt, not_lt.2 ht.1, not_lt.2 ht.2]

/-- **The radial continuation is a chord window.** If `tl ≤ tr` and `c(tl), c(tr) ≠ 0`, then for
every `R ≥ 0` the radial continuation has the chord window of `GlobalTensorRigidity3D.ChordWindow`
(#1725): some `a ≤ b` with both ends outside the closed `R`-ball and the curve outside `ball 0 R`
off `[a, b]`. The window contains `[tl, tr]`. -/
theorem chordWindow_radialExt {c : ℝ → E3} {tl tr R : ℝ} (hR : 0 ≤ R) (h : tl ≤ tr)
    (hl : c tl ≠ 0) (hr' : c tr ≠ 0) :
    ∃ a b, a ≤ tl ∧ tr ≤ b ∧ R < ‖radialExt c tl tr a‖ ∧ R < ‖radialExt c tl tr b‖ ∧
      ∀ t ∉ Icc a b, radialExt c tl tr t ∉ Metric.ball 0 R := by
  have hnl : 0 < ‖c tl‖ := norm_pos_iff.2 hl
  have hnr : 0 < ‖c tr‖ := norm_pos_iff.2 hr'
  set a := tl - (R + 1) / ‖c tl‖
  set b := tr + (R + 1) / ‖c tr‖
  have ha : a < tl := by
    have : 0 < (R + 1) / ‖c tl‖ := by positivity
    simp only [a]; linarith
  have hb : tr < b := by
    have : 0 < (R + 1) / ‖c tr‖ := by positivity
    simp only [b]; linarith
  -- norms on the rays
  have hlow : ∀ t, t < tl → ‖radialExt c tl tr t‖ = (1 + (tl - t)) * ‖c tl‖ := by
    intro t ht
    simp only [radialExt, ht, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
  have hhigh : ∀ t, tr < t → ‖radialExt c tl tr t‖ = (1 + (t - tr)) * ‖c tr‖ := by
    intro t ht
    have : ¬ t < tl := by linarith
    simp only [radialExt, this, ht, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
  have hea : (tl - a) * ‖c tl‖ = R + 1 := by simp only [a]; field_simp; ring
  have heb : (b - tr) * ‖c tr‖ = R + 1 := by simp only [b]; field_simp; ring
  refine ⟨a, b, ha.le, hb.le, ?_, ?_, fun t ht => ?_⟩
  · rw [hlow a ha]; nlinarith
  · rw [hhigh b hb]; nlinarith
  · rw [Metric.mem_ball, dist_zero_right, not_lt]
    rcases not_and_or.1 ht with h1 | h1
    · push Not at h1
      rw [hlow t (h1.trans ha)]
      have : (tl - a) * ‖c tl‖ ≤ (tl - t) * ‖c tl‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hnl.le
      nlinarith
    · push Not at h1
      rw [hhigh t (hb.trans h1)]
      have : (b - tr) * ‖c tr‖ ≤ (t - tr) * ‖c tr‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hnr.le
      nlinarith

/-- **The rays only move outward**: off `[tl, tr]` the radial continuation has norm at least
`min ‖c tl‖ ‖c tr‖`. So with both ends outside `closedBall 0 R₀ ⊇ M`, the rays stay outside `M`
and a field vanishing off `M` is zero on them (the end theorem's pointwise `hsupp`). -/
theorem radialExt_norm_ge {c : ℝ → E3} {tl tr t : ℝ} (hlr : tl ≤ tr) (ht : t ∉ Icc tl tr) :
    min ‖c tl‖ ‖c tr‖ ≤ ‖radialExt c tl tr t‖ := by
  rcases not_and_or.1 ht with h | h
  · push Not at h
    simp only [radialExt, h, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    nlinarith [min_le_left ‖c tl‖ ‖c tr‖, norm_nonneg (c tl)]
  · push Not at h
    have : ¬ t < tl := fun h' => by linarith
    simp only [radialExt, this, h, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    nlinarith [min_le_right ‖c tl‖ ‖c tr‖, norm_nonneg (c tr)]

/-- **Control: continuing along the INCOMING radial direction re-enters.** The ray
`(1 - (t - tr)) • p` from `p ≠ 0` reaches `0` (the centre, inside every ball of positive radius) at
`t = tr + 1`, so no chord window can come from it. -/
theorem incoming_ray_reenters {p : E3} {tr R : ℝ} (hR : 0 < R) :
    (1 - ((tr + 1) - tr)) • p ∈ Metric.ball (0 : E3) R := by
  simp [hR]

end MathlibExt.Analysis.Scattering.CollarConvexity3D
