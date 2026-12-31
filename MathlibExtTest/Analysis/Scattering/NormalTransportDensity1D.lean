/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalTransportDensity1D

/-!
# Tests for `NormalTransportDensity1D` (W6b on the graph space)

Non-vacuity: `w(x) = 1 - χ(x / a)` for `x > 0` (zero for `x ≤ 0`) equals `1` on `(0, a]`, so it does
NOT vanish near `x = 0`, and it is in the graph space for `r = 1`. The estimate applies to it.
-/

namespace MathlibExtTest.Analysis.Scattering.NormalTransportDensity1D

open MathlibExt.Analysis.Scattering.NormalTransportODE1D
open MathlibExt.Analysis.Scattering.NormalTransportDensity1D
open Real MeasureTheory Set Filter Topology

/-- The witness: `1` near `0⁺`, cut off at `2a`. -/
noncomputable def w (a x : ℝ) : ℂ := if 0 < x then ((1 - chi (x / a) : ℝ) : ℂ) else 0

lemma w_eq_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hxa : x ≤ a) : w a x = 1 := by
  simp [w, hx, chi_eq_zero ((div_le_one ha).2 hxa)]

lemma w_germ {a x : ℝ} (hx : 0 < x) :
    w a =ᶠ[𝓝 x] fun y => ((1 - chi (y / a) : ℝ) : ℂ) := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [w, mem_Ioi.1 hy]

lemma hasDerivAt_w {a x : ℝ} (hx : 0 < x) :
    HasDerivAt (w a) (((-(deriv chi (x / a) * (1 / a))) : ℝ) : ℂ) x := by
  have hc : HasDerivAt chi (deriv chi (x / a)) (x / a) :=
    ((contDiff_chi.differentiable one_ne_zero) _).hasDerivAt
  have h0 := HasDerivAt.comp (h₂ := chi) x hc ((hasDerivAt_id' x).div_const a)
  have h1 : HasDerivAt (fun y => chi (y / a)) (deriv chi (x / a) * (1 / a)) x := h0
  have h2 := ((hasDerivAt_const x (1 : ℝ)).sub h1).ofReal_comp
  refine (h2.congr_of_eventuallyEq (w_germ hx)).congr_deriv ?_
  push_cast; ring

lemma T_w {a x : ℝ} (hx : 0 < x) :
    T (w a) x = ((x ^ 2 * (-(deriv chi (x / a) * (1 / a))) : ℝ) : ℂ) := by
  simp only [T, (hasDerivAt_w hx).deriv]; push_cast; ring

lemma w_neg {a x : ℝ} (hx : x < 0) : w a =ᶠ[𝓝 x] 0 := by
  filter_upwards [Iio_mem_nhds hx] with y hy
  simp [w, not_lt.2 (le_of_lt (mem_Iio.1 hy))]

lemma T_w_nonpos {a x : ℝ} (hx : x ≤ 0) : T (w a) x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · simp [T, (w_neg hx).deriv_eq]
  · simp [T, hx]

lemma w_eq_zero_of_le {a x : ℝ} (ha : 0 < a) (hx : 2 * a ≤ x) : w a x = 0 := by
  have hx0 : 0 < x := by linarith
  simp [w, hx0, chi_eq_one ((le_div_iff₀ ha).2 (by linarith))]

lemma deriv_chi_div_eq_zero {a x : ℝ} (ha : 0 < a) (hx : 2 * a < x) : deriv chi (x / a) = 0 :=
  deriv_chi_eq_zero (Or.inr ((lt_div_iff₀ ha).2 (by linarith)))

lemma graphAdm_w {a : ℝ} (ha : 0 < a) : GraphAdm 1 (2 * a) (w a) where
  smooth := by
    refine ContDiffOn.congr (f := fun y => ((1 - chi (y / a) : ℝ) : ℂ)) ?_ fun y hy => ?_
    · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_chi.comp
        (contDiff_id.div_const a)))).contDiffOn
    · simp [w, mem_Ioi.1 hy]
  supp := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    by_contra hn
    rcases not_and_or.1 hn with h0 | h2
    · exact hx (by simp [w, not_lt.2 (le_of_lt (not_le.1 h0))])
    · exact hx (w_eq_zero_of_le ha (le_of_lt (not_le.1 h2)))
  int_v := by
    have hi : IntegrableOn (fun x => ‖((1 - chi (x / a) : ℝ) : ℂ)‖ ^ 2) (Ioc 0 (2 * a)) :=
      (((continuous_norm.comp (Complex.continuous_ofReal.comp (continuous_const.sub
        (contDiff_chi.continuous.comp (continuous_id.div_const a))))).pow 2).integrableOn_Icc
        ).mono_set Ioc_subset_Icc_self
    refine (hi.integrable_indicator measurableSet_Ioc).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc 0 (2 * a)
    · beta_reduce; rw [indicator_of_mem hx, wt_one hx.1.ne', one_mul]; simp [w, hx.1]
    · rw [indicator_of_notMem hx]
      rcases not_and_or.1 hx with h0 | h2
      · simp [w, h0]
      · simp [w_eq_zero_of_le ha (le_of_lt (not_le.1 h2))]
  int_T := by
    have hcd := contDiff_chi.continuous_deriv le_rfl
    have hi : IntegrableOn (fun x => ‖((x ^ 2 * (-(deriv chi (x / a) * (1 / a))) : ℝ) : ℂ)‖ ^ 2)
        (Ioc 0 (2 * a)) := by
      refine (Continuous.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      fun_prop
    refine (hi.integrable_indicator measurableSet_Ioc).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc 0 (2 * a)
    · beta_reduce; rw [indicator_of_mem hx, wt_one hx.1.ne', one_mul, T_w hx.1]
    · rw [indicator_of_notMem hx]
      rcases not_and_or.1 hx with h0 | h2
      · simp [T_w_nonpos (not_lt.1 h0)]
      · have hx0 : 0 < x := by linarith [not_le.1 h2]
        simp [T_w hx0, deriv_chi_div_eq_zero ha (not_le.1 h2)]

/-- The witness is `1` at `x = a/2`: it does not vanish near `0`. -/
example : w (1 / 16) (1 / 32) = 1 := w_eq_one (by norm_num) (by norm_num) (by norm_num)

/-- The graph-space estimate applies to it (`F = 1`, `r = 1`, `c = 1/4`, `c' = 1/8`, `b = 0`). -/
example : √(nrm 1 (w (1 / 16))) + √(nrm 1 (T (w (1 / 16)))) ≤
    (3 / 1 + 2) * √(nrm 1 (opA 1 (fun _ => 0) (w (1 / 16)))) :=
  transport_estimate_graph (c' := 2 * (1 / 16)) (c := 1 / 4) (β := 0) (B := 0) (by norm_num)
    one_pos (by norm_num) le_rfl (by norm_num) continuousOn_const (fun _ _ => by simp)
    (graphAdm_w (by norm_num))

/-- The cutoff of a graph-space `v` is admissible. -/
example {v : ℝ → ℂ} (h : GraphAdm 1 (1 / 8) v) : Adm (1 / 4) (cut 3 v) :=
  cut_adm (by norm_num) (by norm_num) h

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportDensity1D.transport_estimate_sq_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transport_estimate_sq_graph

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportDensity1D.transport_estimate_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transport_estimate_graph

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportDensity1D.cut_adm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cut_adm

end MathlibExtTest.Analysis.Scattering.NormalTransportDensity1D
