/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hamilton's force of selection on age-specific survival and fecundity

Discrete ages `x = 1, …, N`, survivorship `l_x = ∏_{a < x} p_a` from age-specific survival
probabilities `p_a > 0`, fecundities `m_x ≥ 0` (some positive), and intrinsic rate `r` solving
the discrete Euler–Lotka equation `∑_{x=1}^N e^{-rx} l_x m_x = 1`. With generation time
`T = ∑_{x=1}^N x e^{-rx} l_x m_x`, this module proves Hamilton's (1966) sensitivity formulas
for log survival and fecundity and the monotonicity of the survival indicator.

## Main results

* `hasDerivAt_root_log_survival`: `∂r / ∂ ln p_a = (∑_{x=a+1}^N e^{-rx} l_x m_x) / T`.
* `hasDerivAt_root_fecundity`: `∂r / ∂ m_a = e^{-ra} l_a / T` for `1 ≤ a ≤ N`.
* `survivalIndicator_antitone`: the survival indicator equals `1 / T` before first reproduction,
  is antitone in age, and strictly drops across any age with positive fecundity.

Sources: W. D. Hamilton, "The moulding of senescence by natural selection", J. Theor. Biol. 12
(1966) 12–45, eq. (8); A. Baudisch, "Hamilton's indicators of the force of selection", Proc.
Natl. Acad. Sci. USA 102 (2005) 8263–8268, eqs. (4a) and (9).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted

open Finset Filter Topology Real

/-- **Survivorship** to age `x`: `l_x = ∏_{a < x} p_a`. -/
def survivorship (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∏ a ∈ range x, p a

/-- The **discrete Euler–Lotka sum** `∑_{x=1}^N e^{-rx} l_x m_x`. -/
noncomputable def lotkaSum (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ x ∈ Icc 1 N, exp (-(r * x)) * survivorship p x * m x

/-- The **generation time** `T = ∑_{x=1}^N x e^{-rx} l_x m_x`. -/
noncomputable def generationTime (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ x ∈ Icc 1 N, (x : ℝ) * exp (-(r * x)) * survivorship p x * m x

/-- **Hamilton's survival indicator** at age `a`: `(∑_{x=a+1}^N e^{-rx} l_x m_x) / T`. -/
noncomputable def survivalIndicator (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) (a : ℕ) : ℝ :=
  (∑ x ∈ Icc (a + 1) N, exp (-(r * x)) * survivorship p x * m x) / generationTime N p m r

/-- Survival probabilities with `p_a` multiplied by `e^u` (a shift of `ln p_a` by `u`). -/
noncomputable def scaleSurvival (p : ℕ → ℝ) (a : ℕ) (u : ℝ) : ℕ → ℝ :=
  Function.update p a (exp u * p a)

private lemma survivorship_pos {p : ℕ → ℝ} (hp : ∀ a, 0 < p a) (x : ℕ) :
    0 < survivorship p x :=
  Finset.prod_pos fun a _ => hp a

private lemma generationTime_pos {N : ℕ} {p m : ℕ → ℝ} (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x)
    (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ) :
    0 < generationTime N p m r := by
  obtain ⟨x₀, hx₀, hm₀⟩ := hrep
  refine Finset.sum_pos' (fun x hx => ?_) ⟨x₀, hx₀, ?_⟩
  · have hx1 : (0 : ℝ) < x :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hx).1)
    exact mul_nonneg (mul_nonneg (mul_nonneg hx1.le (exp_pos _).le) (survivorship_pos hp x).le)
      (hm x)
  · have hx1 : (0 : ℝ) < x₀ :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hx₀).1)
    exact mul_pos (mul_pos (mul_pos hx1 (exp_pos _)) (survivorship_pos hp x₀)) hm₀

private lemma hasDerivAt_exp_neg_mul_const (x : ℕ) (c s : ℝ) :
    HasDerivAt (fun t => exp (-(t * (x : ℝ))) * c)
      (-((x : ℝ) * exp (-(s * (x : ℝ))) * c)) s := by
  have h1 : HasDerivAt (fun t => -(t * (x : ℝ))) (-(x : ℝ)) s := by
    simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (x : ℝ)).fun_neg
  have h2 : HasDerivAt (fun t => exp (-(t * (x : ℝ)))) (exp (-(s * (x : ℝ))) * (-(x : ℝ))) s :=
    h1.exp
  convert h2.mul_const c using 1
  ring

private lemma hasDerivAt_lotkaSum (N : ℕ) (p m : ℕ → ℝ) (s : ℝ) :
    HasDerivAt (lotkaSum N p m) (-generationTime N p m s) s := by
  unfold lotkaSum generationTime
  rw [← Finset.sum_neg_distrib]
  have h : ∀ x ∈ Icc 1 N,
      HasDerivAt (fun t => exp (-(t * (x : ℝ))) * survivorship p x * m x)
        (-((x : ℝ) * exp (-(s * (x : ℝ))) * survivorship p x * m x)) s := fun x _ => by
    have h0 := hasDerivAt_exp_neg_mul_const x (survivorship p x * m x) s
    convert h0 using 1
    · ext t; ring
    · ring
  exact HasDerivAt.fun_sum h

private lemma continuous_generationTime (N : ℕ) (p m : ℕ → ℝ) :
    Continuous (generationTime N p m) := by
  unfold generationTime
  fun_prop

/-- Elementary 1D implicit-function lemma for perturbations of the form `G(s) + φ(u) H(s) = 1`. -/
private lemma exists_hasDerivAt_root_add_mul {G G' H H' φ : ℝ → ℝ} {r φ' : ℝ}
    (hG_eq : G r = 1) (hG_deriv : ∀ s, HasDerivAt G (G' s) s) (hG'_cont : ContinuousAt G' r)
    (hG'_neg : G' r < 0) (hH_deriv : ∀ s, HasDerivAt H (H' s) s) (hH'_cont : ContinuousAt H' r)
    (hφ0 : φ 0 = 0) (hφ_deriv : HasDerivAt φ φ' 0) :
    ∃ R : ℝ → ℝ, R 0 = r ∧ (∀ᶠ u in 𝓝 0, G (R u) + φ u * H (R u) = 1) ∧
      HasDerivAt R (-(φ' * H r) / G' r) 0 := by
  classical
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s => (hG_deriv s).continuousAt
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH_deriv s).continuousAt
  have hφ_cont : ContinuousAt φ 0 := hφ_deriv.continuousAt
  have hG'_half : ∀ᶠ s in 𝓝 r, G' s < G' r / 2 :=
    hG'_cont.eventually (Iio_mem_nhds (by linarith))
  have hH'_bd : ∀ᶠ s in 𝓝 r, |H' s| < |H' r| + 1 :=
    (continuous_abs.continuousAt.comp hH'_cont).eventually
      (Iio_mem_nhds (show |H' r| < |H' r| + 1 by linarith))
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp (hG'_half.and hH'_bd)
  let δ₀ : ℝ := δ₁ / 2
  have hδ₀ : 0 < δ₀ := half_pos hδ₁
  let M : ℝ := |H' r| + 1
  have hM : 0 < M := by positivity
  let ε₀ : ℝ := (-G' r / 2) / M
  have hε₀ : 0 < ε₀ := div_pos (by linarith) hM
  let F : ℝ → ℝ → ℝ := fun u s => G s + φ u * H s
  have hF_deriv : ∀ u s, HasDerivAt (F u) (G' s + φ u * H' s) s := fun u s =>
    (hG_deriv s).add ((hH_deriv s).const_mul (φ u))
  have hF_cont : ∀ u, Continuous (F u) := fun u => hG_cont.add (continuous_const.mul hH_cont)
  have hφ_small : ∀ᶠ u in 𝓝 0, |φ u| < ε₀ := by
    have h0 : |φ 0| < ε₀ := by simp [hφ0, hε₀]
    exact (continuous_abs.continuousAt.comp hφ_cont).eventually (Iio_mem_nhds h0)
  have hF_anti : ∀ u, |φ u| < ε₀ → StrictAntiOn (F u) (Set.Icc (r - δ₀) (r + δ₀)) := by
    intro u hu
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hF_cont u).continuousOn fun s hs => ?_
    have hs_mem : s ∈ Set.Icc (r - δ₀) (r + δ₀) := interior_subset hs
    have hdist : dist s r < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have h1 := hs_mem.1
      have h2 := hs_mem.2
      have hδlt : δ₀ < δ₁ := half_lt_self hδ₁
      constructor <;> linarith
    obtain ⟨hGs, hHs⟩ := hball hdist
    rw [(hF_deriv u s).deriv]
    have hprod : φ u * H' s < -G' r / 2 := by
      calc φ u * H' s ≤ |φ u * H' s| := le_abs_self _
        _ = |φ u| * |H' s| := abs_mul _ _
        _ ≤ |φ u| * M := mul_le_mul_of_nonneg_left hHs.le (abs_nonneg _)
        _ < ε₀ * M := mul_lt_mul_of_pos_right hu hM
        _ = -G' r / 2 := div_mul_cancel₀ _ hM.ne'
    linarith
  have hG_anti : StrictAntiOn G (Set.Icc (r - δ₀) (r + δ₀)) := by
    have h0 : |φ 0| < ε₀ := by simp [hφ0, hε₀]
    have h := hF_anti 0 h0
    have hF0 : F 0 = G := by ext s; simp [F, hφ0]
    rwa [hF0] at h
  have hF_tendsto : ∀ s, Tendsto (fun u => F u s) (𝓝 0) (𝓝 (G s)) := fun s => by
    have h : Tendsto (fun u => G s + φ u * H s) (𝓝 0) (𝓝 (G s + φ 0 * H s)) :=
      tendsto_const_nhds.add (hφ_cont.tendsto.mul tendsto_const_nhds)
    simpa only [hφ0, zero_mul, add_zero] using h
  have hG_lt : ∀ δ, 0 < δ → δ ≤ δ₀ → G (r + δ) < 1 ∧ 1 < G (r - δ) := by
    intro δ hδ hδle
    have hmem_r : r ∈ Set.Icc (r - δ₀) (r + δ₀) := ⟨by linarith, by linarith⟩
    have hmem_hi : r + δ ∈ Set.Icc (r - δ₀) (r + δ₀) := ⟨by linarith, by linarith⟩
    have hmem_lo : r - δ ∈ Set.Icc (r - δ₀) (r + δ₀) := ⟨by linarith, by linarith⟩
    exact ⟨hG_eq ▸ hG_anti hmem_r hmem_hi (by linarith),
      hG_eq ▸ hG_anti hmem_lo hmem_r (by linarith)⟩
  let P (u : ℝ) : Prop := ∃ s ∈ Set.Icc (r - δ₀) (r + δ₀), F u s = 1
  have hP_ev : ∀ᶠ u in 𝓝 0, P u := by
    obtain ⟨hhi, hlo⟩ := hG_lt δ₀ hδ₀ le_rfl
    filter_upwards [(hF_tendsto (r + δ₀)).eventually (Iio_mem_nhds hhi),
      (hF_tendsto (r - δ₀)).eventually (Ioi_mem_nhds hlo)] with u h1 h2
    have hmem : (1 : ℝ) ∈ Set.Icc (F u (r + δ₀)) (F u (r - δ₀)) := ⟨h1.le, h2.le⟩
    exact intermediate_value_Icc' (by linarith) (hF_cont u).continuousOn hmem
  let R : ℝ → ℝ := fun u => if u = 0 then r else if h : P u then Classical.choose h else r
  have hR0 : R 0 = r := by simp [R]
  have hR_sol : ∀ᶠ u in 𝓝 0, F u (R u) = 1 ∧ R u ∈ Set.Icc (r - δ₀) (r + δ₀) := by
    filter_upwards [hP_ev] with u hu
    by_cases hu0 : u = 0
    · subst hu0
      exact ⟨by simp [F, hR0, hφ0, hG_eq], ⟨by linarith, by linarith⟩⟩
    · have hspec := Classical.choose_spec hu
      simp only [R, hu0, ↓reduceIte, hu, ↓reduceDIte]
      exact ⟨hspec.2, hspec.1⟩
  have hR_tendsto : Tendsto R (𝓝 0) (𝓝 r) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (ε / 2) δ₀
    have hδ : 0 < δ := lt_min (half_pos hε) hδ₀
    have hδle : δ ≤ δ₀ := min_le_right _ _
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    obtain ⟨hhi, hlo⟩ := hG_lt δ hδ hδle
    filter_upwards [hφ_small, hR_sol, (hF_tendsto (r + δ)).eventually (Iio_mem_nhds hhi),
      (hF_tendsto (r - δ)).eventually (Ioi_mem_nhds hlo)] with u hu ⟨hFu, hRmem⟩ h1 h2
    have hanti := hF_anti u hu
    have hmem_hi : r + δ ∈ Set.Icc (r - δ₀) (r + δ₀) := ⟨by linarith, by linarith⟩
    have hmem_lo : r - δ ∈ Set.Icc (r - δ₀) (r + δ₀) := ⟨by linarith, by linarith⟩
    have hlow : r - δ < R u := by
      by_contra hle
      push Not at hle
      have hge : F u (r - δ) ≤ F u (R u) := hanti.antitoneOn hRmem hmem_lo hle
      linarith
    have hhigh : R u < r + δ := by
      by_contra hle
      push Not at hle
      have hle' : F u (R u) ≤ F u (r + δ) := hanti.antitoneOn hmem_hi hRmem hle
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hR_deriv : HasDerivAt R (-(φ' * H r) / G' r) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    let q : ℝ → ℝ := Function.update (slope G r) r (G' r)
    have hq_cont : ContinuousAt q r := continuousAt_update_same.mpr (hG_deriv r).tendsto_slope
    have hq_r : q r = G' r := Function.update_self r (G' r) (slope G r)
    have hq_mul : ∀ s, q s * (s - r) = G s - G r := fun s => by
      by_cases hsr : s = r
      · subst hsr; simp
      · simp only [q, Function.update_of_ne hsr, slope_def_field]
        exact div_mul_cancel₀ _ (sub_ne_zero.mpr hsr)
    have hqR_tendsto : Tendsto (fun u => q (R u)) (𝓝[≠] 0) (𝓝 (G' r)) := by
      have h1 : Tendsto (fun u => q (R u)) (𝓝 0) (𝓝 (q r)) := hq_cont.tendsto.comp hR_tendsto
      rw [hq_r] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hHR_tendsto : Tendsto (fun u => H (R u)) (𝓝[≠] 0) (𝓝 (H r)) :=
      ((hH_cont.continuousAt.tendsto).comp hR_tendsto).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun u => -(slope φ 0 u * H (R u)) / q (R u))
        (𝓝[≠] 0) (𝓝 (-(φ' * H r) / G' r)) :=
      ((hφ_deriv.tendsto_slope.mul hHR_tendsto).neg).div hqR_tendsto hG'_neg.ne
    refine hlim.congr' ?_
    have hq_ne : ∀ᶠ u in 𝓝[≠] 0, q (R u) ≠ 0 :=
      hqR_tendsto.eventually (isOpen_ne.mem_nhds hG'_neg.ne)
    have hsol_ne : ∀ᶠ u in 𝓝[≠] 0, F u (R u) = 1 :=
      (hR_sol.mono fun _ h => h.1).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsol_ne, hq_ne] with u hu hFu hqu
    have hu0 : u ≠ 0 := hu
    have hdiff : q (R u) * (R u - r) = -(φ u * H (R u)) := by
      rw [hq_mul (R u), hG_eq]
      dsimp only [F] at hFu
      linarith
    simp only [slope_def_field, hR0, hφ0, sub_zero]
    field_simp [hu0, hqu]
    linear_combination -hdiff
  exact ⟨R, hR0, hR_sol.mono fun _ h => h.1, hR_deriv⟩

private lemma survivorship_scaleSurvival_of_le {p : ℕ → ℝ} {a x : ℕ} {u : ℝ} (hxa : x ≤ a) :
    survivorship (scaleSurvival p a u) x = survivorship p x := by
  refine Finset.prod_congr rfl fun b hb => ?_
  have hba : b ≠ a := Nat.ne_of_lt (lt_of_lt_of_le (mem_range.mp hb) hxa)
  exact Function.update_of_ne hba _ p

private lemma survivorship_scaleSurvival_of_lt {p : ℕ → ℝ} {a x : ℕ} {u : ℝ} (hax : a < x) :
    survivorship (scaleSurvival p a u) x = exp u * survivorship p x := by
  unfold survivorship
  have ha : a ∈ range x := mem_range.mpr hax
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ ha]
  have hrest :
      ∏ b ∈ (range x).erase a, scaleSurvival p a u b = ∏ b ∈ (range x).erase a, p b :=
    Finset.prod_congr rfl fun b hb => Function.update_of_ne (ne_of_mem_erase hb) _ p
  rw [hrest, scaleSurvival, Function.update_self, mul_assoc]

private lemma lotkaSum_scaleSurvival (N : ℕ) (p m : ℕ → ℝ) (a : ℕ) (u s : ℝ) :
    lotkaSum N (scaleSurvival p a u) m s =
      lotkaSum N p m s +
        (exp u - 1) * ∑ x ∈ Icc (a + 1) N, exp (-(s * x)) * survivorship p x * m x := by
  have hfilter : Icc (a + 1) N = (Icc 1 N).filter (fun x => a < x) := by
    ext x
    simp only [mem_Icc, mem_filter]
    omega
  rw [hfilter, Finset.mul_sum, lotkaSum, lotkaSum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hax : a < x
  · simp only [hax, ↓reduceIte, survivorship_scaleSurvival_of_lt hax]
    ring
  · simp only [hax, ↓reduceIte, survivorship_scaleSurvival_of_le (Nat.le_of_not_lt hax), add_zero]

private lemma lotkaSum_update_fecundity (N : ℕ) (p m : ℕ → ℝ) {a : ℕ} (ha : a ∈ Icc 1 N)
    (ε s : ℝ) :
    lotkaSum N p (Function.update m a (m a + ε)) s =
      lotkaSum N p m s + ε * (exp (-(s * a)) * survivorship p a) := by
  unfold lotkaSum
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
  have hrest :
      ∑ x ∈ (Icc 1 N).erase a, exp (-(s * x)) * survivorship p x *
          Function.update m a (m a + ε) x =
        ∑ x ∈ (Icc 1 N).erase a, exp (-(s * x)) * survivorship p x * m x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
  rw [hrest, Function.update_self]
  ring

/-- **Hamilton's survival sensitivity** (Hamilton 1966, eq. (8)). With `p_x > 0` for every age
`x`, `m_x ≥ 0`, some `m_x > 0` for `1 ≤ x ≤ N`, and `r` a root of the Euler–Lotka equation, the
root `R(u)` of the equation after shifting `ln p_a` by `u` exists near `u = 0`, equals `r` at
`0`, and has derivative `(∑_{x=a+1}^N e^{-rx} l_x m_x) / T` there.

Sources: Hamilton (1966), eq. (8); Baudisch (2005), eq. (4a). -/
public theorem hasDerivAt_root_log_survival (N : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ)
    (hr : lotkaSum N p m r = 1) (a : ℕ) :
    ∃ R : ℝ → ℝ, R 0 = r ∧ (∀ᶠ u in 𝓝 0, lotkaSum N (scaleSurvival p a u) m (R u) = 1) ∧
      HasDerivAt R (survivalIndicator N p m r a) 0 := by
  let H : ℝ → ℝ := fun s => ∑ x ∈ Icc (a + 1) N, exp (-(s * x)) * survivorship p x * m x
  let H' : ℝ → ℝ := fun s =>
    ∑ x ∈ Icc (a + 1) N, -((x : ℝ) * exp (-(s * x)) * survivorship p x * m x)
  have hH_deriv : ∀ s, HasDerivAt H (H' s) s := fun s => by
    refine HasDerivAt.fun_sum fun x _ => ?_
    have h0 := hasDerivAt_exp_neg_mul_const x (survivorship p x * m x) s
    convert h0 using 1
    · ext t; ring
    · ring
  have hH'_cont : ContinuousAt H' r := by
    refine Continuous.continuousAt ?_
    fun_prop
  have hφ_deriv : HasDerivAt (fun u => exp u - 1) 1 0 := by
    simpa only [exp_zero] using (Real.hasDerivAt_exp 0).sub_const 1
  have hT_pos : 0 < generationTime N p m r := generationTime_pos hp hm hrep r
  obtain ⟨R, hR0, hR_sol, hR_deriv⟩ := exists_hasDerivAt_root_add_mul
    (G := lotkaSum N p m) (G' := fun s => -generationTime N p m s) (H := H) (H' := H')
    (φ := fun u => exp u - 1) (r := r) (φ' := 1)
    hr (hasDerivAt_lotkaSum N p m) (continuous_generationTime N p m).neg.continuousAt
    (neg_lt_zero.mpr hT_pos) hH_deriv hH'_cont (by simp) hφ_deriv
  refine ⟨R, hR0, hR_sol.mono fun u hu => by rwa [lotkaSum_scaleSurvival], ?_⟩
  convert hR_deriv using 1
  unfold survivalIndicator
  dsimp only [H]
  rw [one_mul, neg_div_neg_eq]

/-- **Hamilton's fecundity sensitivity** (Hamilton 1966). With `p_a > 0` for all `a`, `m_x ≥ 0`
for all `x`, some `m_x > 0` with `1 ≤ x ≤ N`, and `r` solving the discrete Euler–Lotka equation
`lotkaSum N p m r = 1`, for an age `1 ≤ a ≤ N` the root `R(ε)` after changing `m_a` to `m_a + ε`
exists near `ε = 0`, equals `r` at `0`, and has derivative `e^{-ra} l_a / T` there.

Sources: Hamilton (1966); Baudisch (2005), eq. (9). -/
public theorem hasDerivAt_root_fecundity (N : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ)
    (hr : lotkaSum N p m r = 1) (a : ℕ) (ha : a ∈ Icc 1 N) :
    ∃ R : ℝ → ℝ, R 0 = r ∧
      (∀ᶠ ε in 𝓝 0, lotkaSum N p (Function.update m a (m a + ε)) (R ε) = 1) ∧
      HasDerivAt R (exp (-(r * a)) * survivorship p a / generationTime N p m r) 0 := by
  let H : ℝ → ℝ := fun s => exp (-(s * a)) * survivorship p a
  let H' : ℝ → ℝ := fun s => -((a : ℝ) * exp (-(s * a)) * survivorship p a)
  have hH_deriv : ∀ s, HasDerivAt H (H' s) s := fun s =>
    hasDerivAt_exp_neg_mul_const a (survivorship p a) s
  have hH'_cont : ContinuousAt H' r := by
    refine Continuous.continuousAt ?_
    fun_prop
  have hT_pos : 0 < generationTime N p m r := generationTime_pos hp hm hrep r
  obtain ⟨R, hR0, hR_sol, hR_deriv⟩ := exists_hasDerivAt_root_add_mul
    (G := lotkaSum N p m) (G' := fun s => -generationTime N p m s) (H := H) (H' := H')
    (φ := id) (r := r) (φ' := 1)
    hr (hasDerivAt_lotkaSum N p m) (continuous_generationTime N p m).neg.continuousAt
    (neg_lt_zero.mpr hT_pos) hH_deriv hH'_cont rfl (hasDerivAt_id 0)
  refine ⟨R, hR0, hR_sol.mono fun ε hε => by rwa [lotkaSum_update_fecundity N p m ha], ?_⟩
  convert hR_deriv using 1
  dsimp only [H]
  rw [one_mul, neg_div_neg_eq]

/-- **The force of selection on survival declines with age** (Hamilton 1966). With `p_a > 0` for
all `a`, `m_x ≥ 0` for all `x`, some `m_x > 0` with `1 ≤ x ≤ N`, and `r` solving the discrete
Euler–Lotka equation `lotkaSum N p m r = 1`: the survival indicator equals `1/T` at every age
`a` with no reproduction at ages `1, …, a`; it never increases from `a` to `a + 1`; and it
strictly decreases from `a` to `a + 1` whenever `a + 1 ≤ N` and `m_{a+1} > 0`.

Sources: Hamilton (1966); Jones, "Notes on Hamilton (1966)". -/
public theorem survivalIndicator_antitone (N : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ)
    (hr : lotkaSum N p m r = 1) :
    (∀ a, (∀ x ∈ Icc 1 a, m x = 0) →
        survivalIndicator N p m r a = (generationTime N p m r)⁻¹) ∧
      (∀ a, survivalIndicator N p m r (a + 1) ≤ survivalIndicator N p m r a) ∧
      ∀ a, a + 1 ≤ N → 0 < m (a + 1) →
        survivalIndicator N p m r (a + 1) < survivalIndicator N p m r a := by
  have hT : 0 < generationTime N p m r := generationTime_pos hp hm hrep r
  have hterm_nonneg : ∀ x : ℕ, 0 ≤ exp (-(r * x)) * survivorship p x * m x := fun x =>
    mul_nonneg (mul_nonneg (exp_pos _).le (survivorship_pos hp x).le) (hm x)
  refine ⟨?_, ?_, ?_⟩
  · intro a hzero
    unfold survivalIndicator
    have hsub : Icc (a + 1) N ⊆ Icc 1 N := fun x hx => by
      simp only [mem_Icc] at hx ⊢; omega
    have hsum_eq : ∑ x ∈ Icc (a + 1) N, exp (-(r * x)) * survivorship p x * m x =
        lotkaSum N p m r := by
      unfold lotkaSum
      refine Finset.sum_subset hsub fun x hx hnot => ?_
      have hx_le : x ∈ Icc 1 a := by
        simp only [mem_Icc] at hx hnot ⊢; omega
      simp [hzero x hx_le]
    rw [hsum_eq, hr, one_div]
  · intro a
    unfold survivalIndicator
    have hsub : Icc (a + 1 + 1) N ⊆ Icc (a + 1) N := fun x hx => by
      simp only [mem_Icc] at hx ⊢; omega
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hterm_nonneg x) hT.le
  · intro a haN hmpos
    unfold survivalIndicator
    have hsplit : Icc (a + 1) N = insert (a + 1) (Icc (a + 1 + 1) N) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : a + 1 ∉ Icc (a + 1 + 1) N := by
      simp only [mem_Icc]; omega
    have hlt :
        ∑ x ∈ Icc (a + 1 + 1) N, exp (-(r * x)) * survivorship p x * m x <
          ∑ x ∈ Icc (a + 1) N, exp (-(r * x)) * survivorship p x * m x := by
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpos : 0 < exp (-(r * ((a + 1 : ℕ) : ℝ))) * survivorship p (a + 1) * m (a + 1) :=
        mul_pos (mul_pos (exp_pos _) (survivorship_pos hp (a + 1))) hmpos
      linarith
    exact div_lt_div_of_pos_right hlt hT

end WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted
