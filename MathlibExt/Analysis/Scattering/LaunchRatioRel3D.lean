/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchRelCalc3D

/-!
# The ratio factor of the kernel as a `Rel` pair (rung K2B-4c, step 3)

The sixth sheet factor of `LaunchSheetProduct3D` is the ratio `Q = (x(Z)/x(Y))^e` of the
boundary weight at the two endpoints (`e = r − 2`), with frozen value `1`. #1698 has only size
bounds for it (`weight_ge_neighbour`), so its joint comparison is proved here, for any two
differentiable positive functions `X_z = x ∘ z` and `X_y = x ∘ y` of the joint variable.

* `cmp_logRatio`: if `m ≤ X_z(p)`, `|X_y(p) − X_z(p)| ≤ ε ≤ m/2`, `‖X_y′ − X_z′‖ ≤ ε′` and
  `‖X_z′‖ ≤ L_z`, then `e (log X_z − log X_y)` is within `|e|·2ε/m` of `0`, and its derivative
  within `|e|(2ε′/m + 2L_z ε/m²)` of `0`.
* `rel_ratio` (headline): `(X_z/X_y)^e` against `1` is a `Rel` pair with envelope `e^{η}`,
  `η = |e|·2ε/m`, the constants of `Rel.exp`.

What the consumer supplies (second review of #1793, 03:25Z addendum): `X_z(p) = x(z) ≥ m ~ c·t`
on the box, and `ε`, `ε′` from the C² bounds of `x` along `z + diag(s)Δ`. Then `ε/m = O(t‖Δ‖)`
and `η ≤ 1` keeps `e^{η} ≤ 2`-type envelopes. Those bounds on `x` are not proved here.
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

namespace MathlibExt.Analysis.Scattering.LaunchRatioRel3D

open MathlibExt.Analysis.Scattering.LaunchRelCalc3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `|log a − log b| ≤ 2ε/m` for `a ≥ m`, `|b − a| ≤ ε ≤ m/2`. -/
theorem abs_log_sub_log_le {a b m ε : ℝ} (hm : 0 < m) (ha : m ≤ a) (hε : |b - a| ≤ ε)
    (hεm : ε ≤ m / 2) : |log a - log b| ≤ 2 * ε / m := by
  have hab := abs_le.1 hε
  have ha0 : 0 < a := hm.trans_le ha
  have hb : m / 2 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : log a - log b ≤ (a - b) / b := by
    rw [← log_div ha0.ne' hb0.ne']
    have := log_le_sub_one_of_pos (div_pos ha0 hb0)
    rwa [show a / b - 1 = (a - b) / b by field_simp] at this
  have h2 : log b - log a ≤ (b - a) / a := by
    rw [← log_div hb0.ne' ha0.ne']
    have := log_le_sub_one_of_pos (div_pos hb0 ha0)
    rwa [show b / a - 1 = (b - a) / a by field_simp] at this
  have h3 : (a - b) / b ≤ 2 * ε / m := by
    rw [div_le_div_iff₀ hb0 hm]; nlinarith
  have h4 : (b - a) / a ≤ 2 * ε / m := by
    rw [div_le_div_iff₀ ha0 hm]; nlinarith
  rw [abs_le]; constructor <;> linarith

/-- **The log of the ratio, against `0`.** -/
theorem cmp_logRatio {Xz Xy : X → ℝ} {Xz' Xy' : X →L[ℝ] ℝ} {p : X} {m ε ε' Lz : ℝ} (e : ℝ)
    (hz : HasFDerivAt Xz Xz' p) (hy : HasFDerivAt Xy Xy' p) (hm : 0 < m) (hzm : m ≤ Xz p)
    (hε : |Xy p - Xz p| ≤ ε) (hεm : ε ≤ m / 2) (hε' : ‖Xy' - Xz'‖ ≤ ε') (hL : ‖Xz'‖ ≤ Lz) :
    Cmp (fun y => e * (log (Xz y) - log (Xy y))) (fun _ => 0)
      (e • ((Xz p)⁻¹ • Xz' - (Xy p)⁻¹ • Xy')) 0 p
      (|e| * (2 * ε / m)) (|e| * (2 * ε' / m + 2 * Lz * ε / m ^ 2)) 0 0 := by
  have hab := abs_le.1 hε
  have ha0 : 0 < Xz p := hm.trans_le hzm
  have hb : m / 2 ≤ Xy p := by linarith
  have hb0 : 0 < Xy p := by linarith
  refine ⟨((hz.log ha0.ne').sub (hy.log hb0.ne')).const_mul e, hasFDerivAt_const _ _, ?_, ?_,
    by simp, by simp⟩
  · simp only [sub_zero, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_log_sub_log_le hm hzm hε hεm) (abs_nonneg e)
  · rw [sub_zero, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg e)
    have hsplit : (Xz p)⁻¹ • Xz' - (Xy p)⁻¹ • Xy' =
        ((Xz p)⁻¹ - (Xy p)⁻¹) • Xz' - (Xy p)⁻¹ • (Xy' - Xz') := by
      ext v; simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    have hinv : |(Xz p)⁻¹ - (Xy p)⁻¹| ≤ 2 * ε / m ^ 2 := by
      rw [inv_sub_inv ha0.ne' hb0.ne', abs_div, abs_of_pos (mul_pos ha0 hb0),
        div_le_div_iff₀ (mul_pos ha0 hb0) (by positivity)]
      have : |Xy p - Xz p| * m ^ 2 ≤ ε * (Xz p * (2 * Xy p)) := by
        have h1 : m ^ 2 ≤ Xz p * (2 * Xy p) := by nlinarith
        calc |Xy p - Xz p| * m ^ 2 ≤ ε * m ^ 2 :=
              mul_le_mul_of_nonneg_right hε (by positivity)
          _ ≤ ε * (Xz p * (2 * Xy p)) :=
              mul_le_mul_of_nonneg_left h1 ((abs_nonneg _).trans hε)
      linarith
    have hyinv : |(Xy p)⁻¹| ≤ 2 / m := by
      rw [abs_inv, abs_of_pos hb0]
      rw [inv_le_comm₀ hb0 (by positivity)]; field_simp; linarith
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
    have hLz : 0 ≤ Lz := (norm_nonneg _).trans hL
    calc ‖((Xz p)⁻¹ - (Xy p)⁻¹) • Xz' - (Xy p)⁻¹ • (Xy' - Xz')‖
        ≤ ‖((Xz p)⁻¹ - (Xy p)⁻¹) • Xz'‖ + ‖(Xy p)⁻¹ • (Xy' - Xz')‖ := norm_sub_le _ _
      _ = |(Xz p)⁻¹ - (Xy p)⁻¹| * ‖Xz'‖ + |(Xy p)⁻¹| * ‖Xy' - Xz'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * ε / m ^ 2 * Lz + 2 / m * ε' := by gcongr
      _ = _ := by ring

/-- **Headline: the ratio factor is a `Rel` pair against `1`.** -/
theorem rel_ratio {Xz Xy : X → ℝ} {Xz' Xy' : X →L[ℝ] ℝ} {p : X} {m ε ε' Lz : ℝ} (e : ℝ)
    (hz : HasFDerivAt Xz Xz' p) (hy : HasFDerivAt Xy Xy' p) (hm : 0 < m) (hzm : m ≤ Xz p)
    (hε : |Xy p - Xz p| ≤ ε) (hεm : ε ≤ m / 2) (hε' : ‖Xy' - Xz'‖ ≤ ε') (hL : ‖Xz'‖ ≤ Lz) :
    let η := |e| * (2 * ε / m)
    let η' := |e| * (2 * ε' / m + 2 * Lz * ε / m ^ 2)
    ∃ Q' : X →L[ℝ] ℝ,
      Rel (fun y => (Xz y / Xy y) ^ e) (fun _ => 1) Q' 0 p (rexp η) η (η * (0 + η') + η')
        (0 + η') := by
  intro η η'
  have hc := cmp_logRatio e hz hy hm hzm hε hεm hε' hL
  have hR := Rel.exp hc
  have hab := abs_le.1 hε
  have ha0 : 0 < Xz p := hm.trans_le hzm
  have hb0 : 0 < Xy p := by linarith
  -- the rpow agrees with the exponential form near `p`
  have hev : (fun y => rexp (e * (log (Xz y) - log (Xy y)))) =ᶠ[nhds p]
      fun y => (Xz y / Xy y) ^ e := by
    have h1 : ∀ᶠ y in nhds p, 0 < Xz y := hz.continuousAt.eventually (lt_mem_nhds ha0)
    have h2 : ∀ᶠ y in nhds p, 0 < Xy y := hy.continuousAt.eventually (lt_mem_nhds hb0)
    filter_upwards [h1, h2] with y hy1 hy2
    rw [rpow_def_of_pos (div_pos hy1 hy2), log_div hy1.ne' hy2.ne', mul_comm]
  have hη : η = |e| * (2 * ε / m) := rfl
  have hG : rexp (max ((fun _ : X => (0 : ℝ)) p)
      ((fun y => e * (log (Xz y) - log (Xy y))) p)) ≤ rexp η := by
    apply exp_le_exp.2
    refine max_le hc.eta_nonneg ?_
    have := hc.2.2.1
    simp only [sub_zero] at this
    exact (le_abs_self _).trans this
  have e0 := hc.eta_nonneg
  have e1 := hc.eta'_nonneg
  have hR' := hR.mono hG le_rfl le_rfl le_rfl e0
    (add_nonneg (mul_nonneg e0 (by linarith)) e1) (by linarith)
  obtain ⟨hf, hg, h1, h2, h3, h4, h5, h6⟩ := hR'
  have ep := hev.eq_of_nhds
  refine ⟨_, hf.congr_of_eventuallyEq hev.symm, hasFDerivAt_const _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only at ep ⊢; rw [← ep]; exact h1
  · simpa using h2
  · dsimp only at ep ⊢; rw [← ep]; simpa using h3
  · exact h4
  · simpa using h5.trans' (by simp)
  · simpa using h6

end MathlibExt.Analysis.Scattering.LaunchRatioRel3D
