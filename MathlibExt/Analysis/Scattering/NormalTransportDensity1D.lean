/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalTransportODE1D
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# W6b on the graph space: `v_N` need not vanish at `x = 0`

`NormalTransportODE1D.transport_estimate` needs `tsupport v ⊆ (0, c)`. Stefanov–Uhlmann–Vasy's
`v_N` (Ann. of Math. 194 (2021)) need not vanish near `x = 0`. This file removes that condition
(REVIEW_W6AB A1). Here `x = 0` is at infinity in scattering terms. With `χ_n(x) = χ(n x)` (zero for
`n x ≤ 1`, one for `n x ≥ 2`), the commutator `x² χ_n' = (n x) · x · χ'(n x)` is `O(x)` on its
support, so dominated convergence passes the estimate to the limit.

## Main results

* `GraphAdm r c' v`: `v` is `C¹` on `(0, ∞)`, `tsupport v ⊆ [0, c']`, and `wt r |v|²` and
  `wt r |T v|²` are integrable (the graph space `v, x²D_x v ∈ H^{0,r}_sc`, supported in `[0, c')`).
* `cut_adm`: `χ_n v` is admissible in the sense of `NormalTransportODE1D.Adm c` when `c' < c`.
* `transport_estimate_sq_graph`, `transport_estimate_graph`: the W6b estimates for `GraphAdm`
  functions, with the same hypotheses and constants.

`c' < c` is needed: the kernel `e^{-F/x}` (`estimate_fails_without_vanishing_at_c`) reaches `x = c`.
No mathematical novelty is claimed.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalTransportDensity1D

open Real MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NormalTransportODE1D

/-! ## 1. The graph space and the cutoff -/

/-- Graph-space `v_N`: `C¹` on `(0, ∞)`, supported in `[0, c']`, with `v, T v ∈ H^{0,r}_sc`. -/
structure GraphAdm (r c' : ℝ) (v : ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ 1 v (Ioi 0)
  supp : tsupport v ⊆ Icc 0 c'
  int_v : Integrable fun x => wt r x * ‖v x‖ ^ 2
  int_T : Integrable fun x => wt r x * ‖T v x‖ ^ 2

/-- The cutoff `χ(s)`: zero for `s ≤ 1`, one for `s ≥ 2`. -/
def chi (s : ℝ) : ℝ := smoothTransition (s - 1)

/-- `χ_n v = χ(n x) v(x)`. -/
def cut (n : ℝ) (v : ℝ → ℂ) (x : ℝ) : ℂ := (chi (n * x) : ℂ) * v x

lemma chi_eq_zero {s : ℝ} (hs : s ≤ 1) : chi s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma chi_eq_one {s : ℝ} (hs : 2 ≤ s) : chi s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma chi_nonneg (s : ℝ) : 0 ≤ chi s := smoothTransition.nonneg _

lemma chi_le_one (s : ℝ) : chi s ≤ 1 := smoothTransition.le_one _

lemma contDiff_chi : ContDiff ℝ 1 chi :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma deriv_chi_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) : deriv chi s = 0 := by
  rcases hs with hs | hs
  · have : chi =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with y hy using chi_eq_zero (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  · have : chi =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy using chi_eq_one (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]

lemma exists_bound_deriv_chi : ∃ M, 0 ≤ M ∧ ∀ s, |deriv chi s| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 2)
    (contDiff_chi.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (1 : ℝ) 2
  · exact (hC s hs).trans (le_max_left _ _)
  · rw [deriv_chi_eq_zero (by simp only [mem_Icc, not_and_or, not_le] at hs; tauto), abs_zero]
    exact le_max_right _ _

/-! ## 2. Support bookkeeping -/

lemma GraphAdm.eq_zero_of_neg {r c' : ℝ} {v : ℝ → ℂ} (h : GraphAdm r c' v) {x : ℝ}
    (hx : x < 0) : v =ᶠ[𝓝 x] 0 := by
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact image_eq_zero_of_notMem_tsupport fun hs => (not_le.2 hy) (h.supp hs).1

lemma GraphAdm.le_of_ne {r c' : ℝ} {v : ℝ → ℂ} (h : GraphAdm r c' v) {x : ℝ} (hx : v x ≠ 0) :
    x ≤ c' :=
  (h.supp (subset_tsupport _ hx)).2

lemma cut_eventually_zero {n : ℝ} (hn : 0 < n) (v : ℝ → ℂ) {x : ℝ} (hx : x < 1 / n) :
    cut n v =ᶠ[𝓝 x] 0 := by
  filter_upwards [Iio_mem_nhds hx] with y hy
  have : n * y ≤ 1 := by rw [mem_Iio, lt_div_iff₀ hn] at hy; linarith
  simp [cut, chi_eq_zero this]

lemma cut_eventually_eq {n : ℝ} (v : ℝ → ℂ) {x : ℝ} (hn : 0 < n) (hx : 2 / n < x) :
    cut n v =ᶠ[𝓝 x] v := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have : 2 ≤ n * y := by rw [mem_Ioi, div_lt_iff₀ hn] at hy; linarith
  simp [cut, chi_eq_one this]

/-- `χ_n v` is admissible on `(0, c)`. -/
theorem cut_adm {r c' c n : ℝ} (hn : 0 < n) (hc : c' < c) {v : ℝ → ℂ} (h : GraphAdm r c' v) :
    Adm c (cut n v) where
  smooth := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : 0 < x
    · have hv : ContDiffAt ℝ 1 v x := h.smooth.contDiffAt (Ioi_mem_nhds hx)
      have hχ : ContDiffAt ℝ 1 (fun y => (chi (n * y) : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_chi.comp (contDiff_const.mul
          contDiff_id))).contDiffAt
      exact hχ.mul hv
    · exact contDiffAt_const.congr_of_eventuallyEq
        (cut_eventually_zero hn v (lt_of_le_of_lt (not_lt.1 hx) (by positivity)))
  supp := by
    have hs : Function.support (cut n v) ⊆ Icc (1 / n) c' := by
      intro x hx
      have hχ : chi (n * x) ≠ 0 := fun h0 => hx (by simp [cut, h0])
      have hv : v x ≠ 0 := fun h0 => hx (by simp [cut, h0])
      refine ⟨?_, h.le_of_ne hv⟩
      by_contra hlt
      exact hχ (chi_eq_zero (by rw [not_le, lt_div_iff₀ hn] at hlt; linarith))
    refine (closure_minimal hs isClosed_Icc).trans fun x hx => ⟨?_, hx.2.trans_lt hc⟩
    exact lt_of_lt_of_le (by positivity) hx.1

/-! ## 3. Domination -/

lemma hasDerivAt_cut {n : ℝ} {v : ℝ → ℂ} {x : ℝ} (hv : HasDerivAt v (deriv v x) x) :
    HasDerivAt (cut n v)
      (((n * deriv chi (n * x) : ℝ) : ℂ) * v x + (chi (n * x) : ℂ) * deriv v x) x := by
  have h1 : HasDerivAt (fun y => chi (n * y)) (deriv chi (n * x) * n) x := by
    have hc : HasDerivAt chi (deriv chi (n * x)) (n * x) :=
      ((contDiff_chi.differentiable one_ne_zero) _).hasDerivAt
    exact hc.comp x ((hasDerivAt_id x).const_mul n |>.congr_deriv (by simp))
  have h2 := (h1.ofReal_comp).mul hv
  convert h2 using 1
  · funext y; simp [cut]
  · push_cast; ring

/-- `|T(χ_n v)| ≤ |T v| + 2 M c' |v|`. -/
lemma norm_T_cut_le {r c' n M : ℝ} (hn : 0 < n) {v : ℝ → ℂ} (h : GraphAdm r c' v)
    (hM : ∀ s, |deriv chi s| ≤ M) (hM0 : 0 ≤ M) (x : ℝ) (hx : 0 < x) :
    ‖T (cut n v) x‖ ≤ ‖T v x‖ + 2 * M * c' * ‖v x‖ := by
  have hv : HasDerivAt v (deriv v x) x :=
    ((h.smooth.contDiffAt (Ioi_mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  rw [T, (hasDerivAt_cut (n := n) hv).deriv, T]
  have hsplit : ((x ^ 2 : ℝ) : ℂ) * (((n * deriv chi (n * x) : ℝ) : ℂ) * v x +
      (chi (n * x) : ℂ) * deriv v x) = ((x ^ 2 * n * deriv chi (n * x) : ℝ) : ℂ) * v x +
      (chi (n * x) : ℂ) * (((x ^ 2 : ℝ) : ℂ) * deriv v x) := by push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_comm _ _))
  · by_cases hv0 : v x = 0
    · simp [hv0]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hxc := h.le_of_ne hv0
    by_cases hs : n * x < 1 ∨ 2 < n * x
    · have hc0 : 0 ≤ c' := hx.le.trans hxc
      rw [deriv_chi_eq_zero hs]; simp only [mul_zero, abs_zero]; positivity
    · push Not at hs
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 * n)]
      have h2 : x ^ 2 * n ≤ 2 * c' := by nlinarith
      calc x ^ 2 * n * |deriv chi (n * x)| ≤ 2 * c' * M :=
            mul_le_mul h2 (hM _) (abs_nonneg _) (by linarith)
        _ = 2 * M * c' := by ring
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (chi_le_one _)

lemma norm_cut_le (n : ℝ) (v : ℝ → ℂ) (x : ℝ) : ‖cut n v x‖ ≤ ‖v x‖ := by
  rw [cut, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (chi_le_one _)

/-! ## 4. Limits -/

lemma wt_zero (r : ℝ) : wt r 0 = 0 := by simp [wt]

/-- Away from `x = 0`, `χ_n v` and `v` have the same germ for large `n`. -/
lemma eventually_cut_germ {r c' : ℝ} {v : ℝ → ℂ} (h : GraphAdm r c' v) {x : ℝ} (hx : x ≠ 0) :
    ∀ᶠ k : ℕ in atTop, cut ((k : ℝ) + 1) v =ᶠ[𝓝 x] v := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · refine Eventually.of_forall fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    filter_upwards [cut_eventually_zero hk v (lt_trans hx (one_div_pos.2 hk)),
      h.eq_zero_of_neg hx] with y h1 h2
    rw [h1, h2]
  · have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_gt_atTop (2 / x)] with k hk
    refine cut_eventually_eq v (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hx] at hk
    linarith

/-- The three integrands converge pointwise (they are eventually equal). -/
lemma tendsto_integrand {r c' : ℝ} {v : ℝ → ℂ} (h : GraphAdm r c' v) (L : (ℝ → ℂ) → ℝ → ℂ)
    (hL : ∀ (u w : ℝ → ℂ) (x : ℝ), u =ᶠ[𝓝 x] w → L u x = L w x) (x : ℝ) :
    Tendsto (fun k : ℕ => wt r x * ‖L (cut ((k : ℝ) + 1) v) x‖ ^ 2) atTop
      (𝓝 (wt r x * ‖L v x‖ ^ 2)) := by
  by_cases hx : x = 0
  · subst hx; simp [wt_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cut_germ h hx] with k hk
    rw [hL _ _ x hk]

lemma local_T (u w : ℝ → ℂ) (x : ℝ) (huw : u =ᶠ[𝓝 x] w) : T u x = T w x := by
  simp only [T, huw.deriv_eq]

lemma local_opA (F : ℝ) (b : ℝ → ℂ) (u w : ℝ → ℂ) (x : ℝ) (huw : u =ᶠ[𝓝 x] w) :
    opA F b u x = opA F b w x := by
  simp only [opA, local_T u w x huw, huw.eq_of_nhds]

lemma integrable_wt_of_adm {c r : ℝ} {u : ℝ → ℂ} (hu : Adm c u) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Ioi 0)) (h0 : ∀ x, x ∉ tsupport u → g x = 0) :
    Integrable fun x => wt r x * ‖g x‖ ^ 2 :=
  hu.integrable ((continuousOn_wt r).mul
    ((continuous_norm.continuousOn.comp hg (mapsTo_univ _ _)).pow 2)) fun x hx => by
    simp [h0 x hx]

lemma continuous_T_of_adm {c : ℝ} {u : ℝ → ℂ} (hu : Adm c u) : Continuous (T u) := by
  unfold T; exact (Complex.continuous_ofReal.comp (continuous_pow 2)).mul hu.continuous_deriv

lemma wt_nonneg_or {r c' : ℝ} {v : ℝ → ℂ} (h : GraphAdm r c' v) (x : ℝ) :
    0 ≤ wt r x ∨ (v x = 0 ∧ T v x = 0) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · right
    have he := h.eq_zero_of_neg hx
    exact ⟨he.eq_of_nhds, by simp [T, he.deriv_eq]⟩
  · left; simp [hx, wt_zero]
  · left; unfold wt; positivity

/-- A dominated-convergence step shared by the three norms. -/
lemma tendsto_nrm {r c' c : ℝ} (hc : c' < c) {v : ℝ → ℂ} (h : GraphAdm r c' v)
    (L : (ℝ → ℂ) → ℝ → ℂ) (hL : ∀ (u w : ℝ → ℂ) (x : ℝ), u =ᶠ[𝓝 x] w → L u x = L w x)
    (hint : ∀ k : ℕ, Integrable fun x => wt r x * ‖L (cut ((k : ℝ) + 1) v) x‖ ^ 2)
    (K : ℝ) (hK : ∀ k : ℕ, ∀ x, 0 < x →
      ‖L (cut ((k : ℝ) + 1) v) x‖ ≤ ‖T v x‖ + K * ‖v x‖)
    (hneg : ∀ k : ℕ, ∀ x, x < 0 → L (cut ((k : ℝ) + 1) v) x = 0) :
    Tendsto (fun k : ℕ => nrm r (L (cut ((k : ℝ) + 1) v))) atTop (𝓝 (nrm r (L v))) := by
  have _ := hc
  refine tendsto_integral_of_dominated_convergence
    (fun x => 2 * (wt r x * ‖T v x‖ ^ 2) + 2 * K ^ 2 * (wt r x * ‖v x‖ ^ 2))
    (fun k => (hint k).aestronglyMeasurable)
    ((h.int_T.const_mul 2).add (h.int_v.const_mul _)) (fun k => Eventually.of_forall
      fun x => ?_) (Eventually.of_forall (tendsto_integrand h L hL))
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [hneg k x hx]
    have he := h.eq_zero_of_neg hx
    simp [he.eq_of_nhds, T, he.deriv_eq]
  · subst hx; simp [wt_zero]
  · have hw : 0 ≤ wt r x := by unfold wt; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := hK k x hx
    have h2 : ‖L (cut ((k : ℝ) + 1) v) x‖ ^ 2 ≤ 2 * ‖T v x‖ ^ 2 + 2 * K ^ 2 * ‖v x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖T v x‖ - K * ‖v x‖)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hw]

/-! ## 5. The estimates on the graph space -/

/-- **W6b on the graph space, squared form.** Same hypotheses as `transport_estimate_sq`; `v` need
not vanish near `x = 0`, only on `[c', ∞)` with `c' < c`. -/
theorem transport_estimate_sq_graph {c' c r F β B : ℝ} (hc : c' < c) (hF : 0 < F)
    (hr : 4 * |r| * c ≤ F) (hB : 0 ≤ B) (hβB : β + B * c ≤ F / 4)
    {b : ℝ → ℂ} (hbc : ContinuousOn b (Ioi 0)) (hb : ∀ x ∈ Ioo 0 c, ‖b x‖ ≤ β + B * x)
    {v : ℝ → ℂ} (h : GraphAdm r c' v) :
    nrm r (T v) + 3 / 8 * F ^ 2 * nrm r v ≤ 2 * nrm r (opA F b v) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_chi
  have hpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have ha : ∀ k : ℕ, Adm c (cut ((k : ℝ) + 1) v) := fun k => cut_adm (hpos k) hc h
  have hz : ∀ k : ℕ, ∀ x, x ∉ tsupport (cut ((k : ℝ) + 1) v) →
      cut ((k : ℝ) + 1) v x = 0 ∧ deriv (cut ((k : ℝ) + 1) v) x = 0 :=
    fun k x hx => ⟨(ha k).eq_zero hx, (ha k).deriv_eq_zero hx⟩
  have hneg0 : ∀ k : ℕ, ∀ x, x < 0 → x ∉ tsupport (cut ((k : ℝ) + 1) v) :=
    fun k x hx hs => (not_lt.2 ((ha k).pos hs).le) hx
  -- the bound on `b` over the support
  have hbK : ∀ x, 0 < x → v x ≠ 0 → ‖b x‖ ≤ |β| + B * c := fun x hx hv0 => by
    have hxc := (h.le_of_ne hv0).trans_lt hc
    have := hb x ⟨hx, hxc⟩
    nlinarith [le_abs_self β, mul_le_mul_of_nonneg_left hxc.le hB]
  set K := 2 * M * c'
  -- the three limits
  have tv := tendsto_nrm hc h (fun u => u) (fun u w x huw => huw.eq_of_nhds)
    (fun k => integrable_wt_of_adm (ha k) (ha k).smooth.continuous.continuousOn
      fun x hx => (hz k x hx).1) 1 (fun k x _ => by
        nlinarith [norm_cut_le ((k : ℝ) + 1) v x, norm_nonneg (T v x)])
    (fun k x hx => (hz k x (hneg0 k x hx)).1)
  have tT := tendsto_nrm hc h T local_T
    (fun k => integrable_wt_of_adm (ha k) (continuous_T_of_adm (ha k)).continuousOn
      fun x hx => by simp [T, (hz k x hx).2]) K
    (fun k x hx => norm_T_cut_le (hpos k) h hM hM0 x hx)
    (fun k x hx => by simp [T, (hz k x (hneg0 k x hx)).2])
  have tA := tendsto_nrm hc h (opA F b) (local_opA F b)
    (fun k => integrable_wt_of_adm (ha k)
      ((continuousOn_const.mul (((continuous_T_of_adm (ha k)).sub (continuous_const.mul
        (ha k).smooth.continuous)).continuousOn)).add (hbc.mul
        (ha k).smooth.continuous.continuousOn))
      fun x hx => by simp [opA, T, (hz k x hx).1, (hz k x hx).2])
    (K + F + (|β| + B * c))
    (fun k x hx => by
      have h1 := norm_T_cut_le (hpos k) h hM hM0 x hx
      have h2 := norm_cut_le ((k : ℝ) + 1) v x
      have h3 : ‖b x * cut ((k : ℝ) + 1) v x‖ ≤ (|β| + B * c) * ‖v x‖ := by
        by_cases hv0 : v x = 0
        · simp [cut, hv0]
        rw [norm_mul]
        exact mul_le_mul (hbK x hx hv0) h2 (norm_nonneg _) ((norm_nonneg _).trans (hbK x hx hv0))
      have h4 : ‖opA F b (cut ((k : ℝ) + 1) v) x‖ ≤ ‖T (cut ((k : ℝ) + 1) v) x‖ +
          F * ‖cut ((k : ℝ) + 1) v x‖ + ‖b x * cut ((k : ℝ) + 1) v x‖ := by
        unfold opA
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF]
      nlinarith [norm_nonneg (v x)])
    (fun k x hx => by simp [opA, T, (hz k x (hneg0 k x hx)).1, (hz k x (hneg0 k x hx)).2])
  refine le_of_tendsto_of_tendsto' (tT.add (tv.const_mul _)) (tA.const_mul 2) fun k => ?_
  exact transport_estimate_sq hF hr hB hβB hbc hb (ha k)

/-- `√a + √t ≤ (3/F + 2) √A` from `t + (3/8) F² a ≤ 2 A`. -/
lemma lin_of_sq {a t A F : ℝ} (hF : 0 < F) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hsq : t + 3 / 8 * F ^ 2 * a ≤ 2 * A) : √a + √t ≤ (3 / F + 2) * √A := by
  have hA : 0 ≤ A := by nlinarith
  have ev : a ≤ (16 / (3 * F ^ 2)) * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  have sA := Real.sqrt_nonneg A
  have s1 : √a ≤ 3 / F * √A := by
    rw [show 3 / F * √A = √((3 / F) ^ 2 * A) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt (ev.trans ?_)
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [sq_nonneg F]
  have s2 : √t ≤ 2 * √A := by
    rw [show 2 * √A = √(2 ^ 2 * A) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

lemma GraphAdm.nrm_nonneg {r c' : ℝ} {v : ℝ → ℂ} (h : GraphAdm r c' v) :
    0 ≤ nrm r v ∧ 0 ≤ nrm r (T v) := by
  constructor <;> refine integral_nonneg fun x => ?_ <;>
    rcases wt_nonneg_or h x with hw | ⟨h1, h2⟩
  · positivity
  · simp [h1]
  · positivity
  · simp [h2]

/-- **W6b on the graph space** (SUV's `‖v_N‖_{0,r} + ‖x²D_x v_N‖_{0,r} ≤ C ‖A_NN v_N‖_{0,r}`,
`C = 3/F + 2`), for `v_N` that need not vanish near `x = 0`. -/
theorem transport_estimate_graph {c' c r F β B : ℝ} (hc : c' < c) (hF : 0 < F)
    (hr : 4 * |r| * c ≤ F) (hB : 0 ≤ B) (hβB : β + B * c ≤ F / 4)
    {b : ℝ → ℂ} (hbc : ContinuousOn b (Ioi 0)) (hb : ∀ x ∈ Ioo 0 c, ‖b x‖ ≤ β + B * x)
    {v : ℝ → ℂ} (h : GraphAdm r c' v) :
    √(nrm r v) + √(nrm r (T v)) ≤ (3 / F + 2) * √(nrm r (opA F b v)) :=
  lin_of_sq hF h.nrm_nonneg.1 h.nrm_nonneg.2
    (transport_estimate_sq_graph hc hF hr hB hβB hbc hb h)

end MathlibExt.Analysis.Scattering.NormalTransportDensity1D
