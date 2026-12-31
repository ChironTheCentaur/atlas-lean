/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique

/-!
# `C¹` and `C²` dependence of an ODE flow on its initial point

Mathlib proves that a solution of a `Cⁿ` autonomous ODE is `Cⁿ` in time
(`ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt`) and Lipschitz in its initial point (Gronwall,
`dist_le_of_trajectories_ODE_of_mem`). This file proves differentiability in the initial point,
with the derivative given by the variational equation, and bootstraps it to `C²`, jointly in
initial point and time. The core theorems (`contDiffOn_one_flow`, `contDiffOn_two_flow`) are
stated for a field `F : E → E` on a real Banach space, for an arbitrary family of solutions `φ q`
(no particular construction of the flow is assumed). The bridge from `ContDiffOn` hypotheses
(`exists_isC2FieldOn_of_contDiffOn`, `contDiffOn_two_flow_joint`) assumes a compact set containing a
closed ball around each point of `S`; in infinite dimension that forces `S = ∅` (Riesz), so these
two are for finite-dimensional `E`. On a general Banach space, supply `IsC1FieldOn` / `IsC2FieldOn`
directly.

## Main definitions

* `IsUniformFDerivOn F DF S`: `DF` is a derivative of `F` uniformly over `S`.
* `IsC1FieldOn F DF S Lf M`, `IsC2FieldOn F DF D2F S Lf M M2`: the uniform `C¹` / `C²` hypotheses
  along `S` (Lipschitz constant, derivative bounds, uniform remainders, uniform continuity).
* `IsFlowOn F φ P S a b`: `φ q` solves `x' = F x` on `[a, b]` from `q` with values in `S`.
* `varSol DF γ a b`: the principal solution `J` of `J' = DF (γ t) ∘ J`, `J a = 1`.
* `augField F DF`, `augDeriv DF D2F`: the augmented field `(x, X) ↦ (F x, DF x ∘ X)` and its
  derivative.

## Main results

* `exists_linear_sol`: global existence on `[a, b]` for a continuous bounded linear ODE (local
  Picard–Lindelöf steps of fixed length, glued).
* `hasFDerivAt_flow_forward`: `q ↦ φ q t` has derivative `J t` at `p` for any solution `J` of the
  variational equation along `φ p` (Gronwall on `φ (p + h) - φ p - J h`).
* `flow_hasFDerivAt_varSol`, `contDiffOn_one_flow`: `C¹` dependence, with derivative
  `varSol DF (φ q) a b t`, continuous in `q`.
* `isC1FieldOn_aug`: the augmented field of a `C²` field is `C¹` on `S × closedBall 0 R`.
* `contDiffOn_two_flow`: `C²` dependence, by `contDiffOn_one_flow` for the augmented field.
* `uniform_data_of_contDiffOn`, `exists_isC2FieldOn_of_contDiffOn`: a field that is `C²` on an
  open set satisfies `IsC2FieldOn` on any `S` whose `δ`-balls lie in a compact subset.
* `contDiffOn_two_flow_joint`: `(q, t) ↦ φ q t` is `C²` on `P × (-T, T)`, by `contDiffOn_two_flow`
  for the rescaled field `(x, σ) ↦ (σ • F x, 0)` on the unit time interval.

## References

* P. Hartman, *Ordinary Differential Equations*, 2nd ed., SIAM 2002, Chapter V, Theorems 3.1
  and 4.1 (differentiability with respect to initial conditions).
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS GSM 140, Section 2.4.
* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press 1960, (10.7) (the Banach-space
  form).
-/

@[expose] public section

open Set Metric Filter Topology Asymptotics
open scoped NNReal

namespace MathlibExt.Analysis.ODE.FlowContDiffDependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `DF` is a derivative of `F` at the points of `S`, uniformly over `S`. -/
def IsUniformFDerivOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : E → V)
    (DF : E → E →L[ℝ] V) (S : Set E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y, ‖y - x‖ ≤ δ → ‖F y - F x - DF x (y - x)‖ ≤ ε * ‖y - x‖

/-- `exp y - 1 ≤ y exp y`. -/
lemma exp_sub_one_le_mul_exp (y : ℝ) : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have hy : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos y]

/-- A crude bound for `gronwallBound 0 K e x`. -/
lemma gronwallBound_zero_le {K e x : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e) :
    gronwallBound 0 K e x ≤ e * x * Real.exp (K * x) := by
  rcases hK.eq_or_lt with h | h
  · subst h; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 h.ne']
    simp only [zero_mul, zero_add]
    have := exp_sub_one_le_mul_exp (K * x)
    rw [div_mul_eq_mul_div, div_le_iff₀ h]
    have : e * (Real.exp (K * x) - 1) ≤ e * (K * x * Real.exp (K * x)) :=
      mul_le_mul_of_nonneg_left this he
    nlinarith


/-- **Differentiability of a flow in its initial point (forward).** Let `F` be Lipschitz on `S`,
with derivative `DF` uniform over `S` and `‖DF‖ ≤ M` there. Let `φ q` solve `x' = F x` on
`[a, b]` with `φ q a = q` and values in `S`, for every `q` near `p`, and let `J` solve the
variational equation `J' = DF (φ p t) ∘ J`, `J a = 1`. Then `q ↦ φ q t` has derivative `J t` at `p`
for every `t ∈ [a, b]`. -/
theorem hasFDerivAt_flow_forward {F : E → E} {DF : E → E →L[ℝ] E} {S : Set E} {Lf : ℝ≥0}
    {M : ℝ} (hM0 : 0 ≤ M) (hLip : LipschitzOnWith Lf F S) (hM : ∀ x ∈ S, ‖DF x‖ ≤ M)
    (hrem : IsUniformFDerivOn F DF S)
    {φ : E → ℝ → E} {P : Set E} {p : E} (hP : P ∈ 𝓝 p) {a b : ℝ}
    (h0 : ∀ q ∈ P, φ q a = q)
    (hcont : ∀ q ∈ P, ContinuousOn (φ q) (Icc a b))
    (hder : ∀ q ∈ P, ∀ t ∈ Ico a b, HasDerivWithinAt (φ q) (F (φ q t)) (Ici t) t)
    (hS : ∀ q ∈ P, ∀ t ∈ Icc a b, φ q t ∈ S)
    {J : ℝ → E →L[ℝ] E} (hJ0 : J a = 1) (hJc : ContinuousOn J (Icc a b))
    (hJ : ∀ t ∈ Ico a b, HasDerivWithinAt J ((DF (φ p t)).comp (J t)) (Ici t) t) :
    ∀ t ∈ Icc a b, HasFDerivAt (fun q => φ q t) (J t) p := by
  intro t ht
  have hpP : p ∈ P := mem_of_mem_nhds hP
  set T := b - a
  have hT : 0 ≤ T := by simp only [T]; linarith [ht.1, ht.2]
  set KL := Real.exp (Lf * T)
  have hKL : 0 < KL := Real.exp_pos _
  set C := KL * T * Real.exp (M * T)
  have hC : 0 ≤ C := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  set ε := c / (C + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hrδ⟩ := hrem ε hε
  have hball : ∀ᶠ h in 𝓝 (0 : E), ‖h‖ ≤ δ / KL :=
    eventually_norm_sub_lt (x₀ := (0 : E)) (ε := δ / KL) (by positivity) |>.mono
      (fun h hh => by simpa using hh.le)
  have hPh : ∀ᶠ h in 𝓝 (0 : E), p + h ∈ P := by
    have : Tendsto (fun h : E => p + h) (𝓝 0) (𝓝 p) := by
      simpa using (tendsto_const_nhds (x := p)).add (tendsto_id (x := 𝓝 (0 : E)))
    exact this hP
  filter_upwards [hball, hPh] with h hh hq
  -- Lipschitz dependence
  have hdist : ∀ s ∈ Icc a b, ‖φ (p + h) s - φ p s‖ ≤ ‖h‖ * KL := by
    intro s hs
    have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => S) (K := Lf)
      (fun _ _ => hLip) (hcont _ hq) (hder _ hq) (fun s hs => hS _ hq s (Ico_subset_Icc_self hs))
      (hcont _ hpP) (hder _ hpP) (fun s hs => hS _ hpP s (Ico_subset_Icc_self hs))
      (δ := ‖h‖) (by rw [h0 _ hq, h0 _ hpP, dist_eq_norm]; simp) s hs
    rw [dist_eq_norm] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (by simp only [T]; linarith [hs.2]) Lf.2
  set u : ℝ → E := fun s => φ (p + h) s - φ p s - J s h
  have hu_cont : ContinuousOn u (Icc a b) :=
    ((hcont _ hq).sub (hcont _ hpP)).sub
      ((ContinuousLinearMap.apply ℝ E h).continuous.comp_continuousOn hJc)
  have hu_der : ∀ s ∈ Ico a b, HasDerivWithinAt u
      (F (φ (p + h) s) - F (φ p s) - (DF (φ p s)).comp (J s) h) (Ici s) s := by
    intro s hs
    have h1 := ((hJ s hs).clm_apply (hasDerivWithinAt_const s (Ici s) h))
    simp only [map_zero, add_zero] at h1
    exact ((hder _ hq s hs).sub (hder _ hpP s hs)).sub h1
  have hu_bound : ∀ s ∈ Ico a b,
      ‖F (φ (p + h) s) - F (φ p s) - (DF (φ p s)).comp (J s) h‖ ≤ M * ‖u s‖ + ε * (‖h‖ * KL) := by
    intro s hs
    have hsI := Ico_subset_Icc_self hs
    have hd := hdist s hsI
    have hy : ‖φ (p + h) s - φ p s‖ ≤ δ := by
      calc _ ≤ ‖h‖ * KL := hd
        _ ≤ δ / KL * KL := mul_le_mul_of_nonneg_right hh hKL.le
        _ = δ := by field_simp
    have hr := hrδ (φ p s) (hS _ hpP s hsI) (φ (p + h) s) hy
    have heq : F (φ (p + h) s) - F (φ p s) - (DF (φ p s)).comp (J s) h =
        (F (φ (p + h) s) - F (φ p s) - DF (φ p s) (φ (p + h) s - φ p s)) + DF (φ p s) (u s) := by
      simp only [u, ContinuousLinearMap.comp_apply, map_sub]; abel
    rw [heq]
    calc _ ≤ ‖F (φ (p + h) s) - F (φ p s) - DF (φ p s) (φ (p + h) s - φ p s)‖
          + ‖DF (φ p s) (u s)‖ := norm_add_le _ _
      _ ≤ ε * (‖h‖ * KL) + M * ‖u s‖ := by
          gcongr
          · exact hr.trans (mul_le_mul_of_nonneg_left hd hε.le)
          · exact ((DF (φ p s)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hM _ (hS _ hpP s hsI)) (norm_nonneg _))
      _ = _ := by ring
  have hu0 : ‖u a‖ ≤ 0 := by simp [u, h0 _ hq, h0 _ hpP, hJ0]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hu_cont hu_der hu0 hu_bound t ht
  have hta : 0 ≤ t - a := by linarith [ht.1]
  have hg2 := gronwallBound_zero_le hM0 (by positivity : 0 ≤ ε * (‖h‖ * KL)) (x := t - a)
  have hfin : ‖u t‖ ≤ ε * C * ‖h‖ := by
    refine (hg.trans hg2).trans ?_
    have htT : t - a ≤ T := by simp only [T]; linarith [ht.2]
    have : Real.exp (M * (t - a)) ≤ Real.exp (M * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT hM0)
    calc ε * (‖h‖ * KL) * (t - a) * Real.exp (M * (t - a))
        ≤ ε * (‖h‖ * KL) * T * Real.exp (M * T) := by gcongr
      _ = ε * C * ‖h‖ := by simp only [C]; ring
  have : ε * C ≤ c := by
    simp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  simpa [u] using hfin.trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))

/-- Hypotheses on a `C¹` field `F` with derivative `DF` along a set `S`: `F` is `Lf`-Lipschitz on
`S`, `‖DF‖ ≤ M` on `S`, `DF` is a uniform derivative on `S`, and `DF` is uniformly continuous on
`S`. -/
structure IsC1FieldOn (F : E → E) (DF : E → E →L[ℝ] E) (S : Set E) (Lf : ℝ≥0) (M : ℝ) :
    Prop where
  nonneg : 0 ≤ M
  lip : LipschitzOnWith Lf F S
  bound : ∀ x ∈ S, ‖DF x‖ ≤ M
  rem : IsUniformFDerivOn F DF S
  ucont : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ ≤ δ → ‖DF y - DF x‖ ≤ ε

/-- `φ q` solves `x' = F x` on `[a, b]` from `q`, with values in `S`, for every `q ∈ P`. -/
structure IsFlowOn (F : E → E) (φ : E → ℝ → E) (P S : Set E) (a b : ℝ) : Prop where
  le : a ≤ b
  init : ∀ q ∈ P, φ q a = q
  cont : ∀ q ∈ P, ContinuousOn (φ q) (Icc a b)
  deriv : ∀ q ∈ P, ∀ t ∈ Ico a b, HasDerivWithinAt (φ q) (F (φ q t)) (Ici t) t
  mem : ∀ q ∈ P, ∀ t ∈ Icc a b, φ q t ∈ S

/-- The coefficient of the variational equation along `γ`, frozen outside `[a, b]`. -/
noncomputable def varCoeff (DF : E → E →L[ℝ] E) (γ : ℝ → E) (a b : ℝ) :
    ℝ → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  fun t => ContinuousLinearMap.compL ℝ E E E (DF (γ (max a (min b t))))

variable [CompleteSpace E]

/-- Local step for a linear ODE: from any time `s` and value `x`, a solution exists on `[s, c]`
when `(M + 1) (c - s) ≤ 1 / 2`. -/
lemma exists_linear_sol_step {B : ℝ → E →L[ℝ] E} (hB : Continuous B) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, ‖B t‖ ≤ M) {s c : ℝ} (hsc : s ≤ c) (hτ : (M + 1) * (c - s) ≤ 1 / 2) (x : E) :
    ∃ β : ℝ → E, β s = x ∧ ∀ t ∈ Icc s c, HasDerivWithinAt β (B t (β t)) (Icc s c) t := by
  have hP : IsPicardLindelof (fun t y => B t y) (tmin := s) (tmax := c) ⟨s, le_rfl, hsc⟩ x
      ⟨‖x‖ + 1, by positivity⟩ 0 ⟨(M + 1) * (2 * ‖x‖ + 1), by positivity⟩
      ⟨M + 1, by positivity⟩ := by
    refine ⟨fun t _ => ?_, fun y _ => ?_, fun t _ y hy => ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun y z => ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      refine ((B t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      change ‖B t‖ ≤ M + 1; linarith [hM t]
    · exact ((ContinuousLinearMap.apply ℝ E y).continuous.comp hB).continuousOn
    · rw [mem_closedBall, dist_eq_norm] at hy
      change ‖y - x‖ ≤ ‖x‖ + 1 at hy
      change ‖B t y‖ ≤ (M + 1) * (2 * ‖x‖ + 1)
      have hy' : ‖y‖ ≤ 2 * ‖x‖ + 1 := by
        have := norm_le_insert' y x; linarith
      refine ((B t).le_opNorm _).trans ?_
      exact mul_le_mul (by linarith [hM t]) hy' (norm_nonneg _) (by positivity)
    · change (M + 1) * (2 * ‖x‖ + 1) * max (c - s) (s - s) ≤ (‖x‖ + 1) - ((0 : ℝ≥0) : ℝ)
      rw [NNReal.coe_zero, sub_zero, sub_self, max_eq_left (by linarith)]
      have h1 : (M + 1) * (2 * ‖x‖ + 1) * (c - s) = (2 * ‖x‖ + 1) * ((M + 1) * (c - s)) := by
        ring
      rw [h1]
      nlinarith [norm_nonneg x]
  obtain ⟨β, hβ0, hβ⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := x)
    (mem_closedBall_self le_rfl)
  exact ⟨β, hβ0, hβ⟩

/-- **Global existence for a bounded continuous linear ODE on `[a, b]`.** -/
lemma exists_linear_sol {B : ℝ → E →L[ℝ] E} (hB : Continuous B) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, ‖B t‖ ≤ M) {a b : ℝ} (hab : a ≤ b) (x₀ : E) :
    ∃ α : ℝ → E, α a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (B t (α t)) (Icc a b) t := by
  set τ : ℝ := 1 / (2 * (M + 1))
  have hτ : 0 < τ := by positivity
  set sN : ℕ → ℝ := fun n => min b (a + n * τ)
  have hsN0 : sN 0 = a := by simp [sN, hab]
  have hsNa : ∀ n, a ≤ sN n := fun n =>
    le_min hab (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hsN_mono : ∀ n, sN n ≤ sN (n + 1) := fun n =>
    min_le_min le_rfl (by push_cast; nlinarith)
  have hsN_step : ∀ n, (M + 1) * (sN (n + 1) - sN n) ≤ 1 / 2 := by
    intro n
    have h1 : sN (n + 1) - sN n ≤ τ := by
      simp only [sN]; push_cast
      rcases le_total b (a + n * τ) with h | h
      · rw [min_eq_left h, min_eq_left (by nlinarith), sub_self]; exact hτ.le
      · rw [min_eq_right h]
        have := min_le_right b (a + (n + 1) * τ); linarith
    calc (M + 1) * (sN (n + 1) - sN n) ≤ (M + 1) * τ := by gcongr
      _ = 1 / 2 := by simp only [τ]; field_simp
  have key : ∀ n : ℕ, ∃ α : ℝ → E, α a = x₀ ∧
      ∀ t ∈ Icc a (sN n), HasDerivWithinAt α (B t (α t)) (Icc a (sN n)) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨β, hβ0, hβ⟩ := exists_linear_sol_step hB hM0 hM (le_refl a) (by simp) x₀
      exact ⟨β, hβ0, by rw [hsN0]; exact hβ⟩
    | succ n ih =>
      obtain ⟨α, hα0, hα⟩ := ih
      set s := sN n
      obtain ⟨β, hβ0, hβ⟩ := exists_linear_sol_step hB hM0 hM (hsN_mono n) (hsN_step n) (α s)
      classical
      set γ : ℝ → E := fun t => if t ≤ s then α t else β t with hγ
      have hγα : ∀ y, y ≤ s → γ y = α y := fun y hy => by simp only [hγ, hy, ↓reduceIte]
      have hγβ : ∀ y, s ≤ y → γ y = β y := by
        intro y hy
        by_cases hys : y ≤ s
        · have : y = s := le_antisymm hys hy
          rw [hγα y hys, this, hβ0]
        · simp only [hγ, hys, ↓reduceIte]
      refine ⟨γ, by rw [hγα a (hsNa n), hα0], fun t ht => ?_⟩
      have hU : Icc a (sN (n + 1)) = Icc a s ∪ Icc s (sN (n + 1)) :=
        (Icc_union_Icc_eq_Icc (hsNa n) (hsN_mono n)).symm
      rw [hU]
      refine HasDerivWithinAt.union ?_ ?_
      · by_cases hts : t ≤ s
        · have h := hα t ⟨ht.1, hts⟩
          have hx := hγα t hts
          exact (h.congr (fun y hy => hγα y hy.2) hx).congr_deriv (by rw [hx])
        · exact HasFDerivWithinAt.of_notMem_closure (by
            rw [closure_Icc]; exact fun h => hts h.2)
      · by_cases hts : s ≤ t
        · have h := hβ t ⟨hts, ht.2⟩
          have hx := hγβ t hts
          exact (h.congr (fun y hy => hγβ y hy.1) hx).congr_deriv (by rw [hx])
        · exact HasFDerivWithinAt.of_notMem_closure (by
            rw [closure_Icc]; exact fun h => hts h.1)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / τ)
  have hbN : sN N = b := by
    simp only [sN]; refine min_eq_left ?_
    rw [div_lt_iff₀ hτ] at hN; linarith
  obtain ⟨α, hα0, hα⟩ := key N
  exact ⟨α, hα0, by rw [← hbN]; exact hα⟩

open Classical in
/-- The principal solution `J` of the variational equation `J' = DF (γ t) ∘ J`, `J a = 1`, on
`[a, b]` (any solution, chosen; it exists by `exists_linear_sol`). -/
noncomputable def varSol (DF : E → E →L[ℝ] E) (γ : ℝ → E) (a b : ℝ) : ℝ → E →L[ℝ] E :=
  if h : ∃ J : ℝ → E →L[ℝ] E, J a = 1 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt J (varCoeff DF γ a b t (J t)) (Icc a b) t then
    Classical.choose h
  else fun _ => 1

omit [CompleteSpace E] in
lemma clamp_eq {a b t : ℝ} (ht : t ∈ Icc a b) : max a (min b t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

omit [CompleteSpace E] in
lemma continuous_varCoeff {DF : E → E →L[ℝ] E} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (fun t => DF (γ t)) (Icc a b)) : Continuous (varCoeff DF γ a b) := by
  have hcl : Continuous fun t : ℝ => max a (min b t) := by fun_prop
  exact (ContinuousLinearMap.compL ℝ E E E).continuous.comp
    (hc.comp_continuous hcl fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩)

set_option maxSynthPendingDepth 2 in
omit [CompleteSpace E] in
lemma exists_bound_varCoeff {DF : E → E →L[ℝ] E} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (fun t => DF (γ t)) (Icc a b)) :
    ∃ M, 0 ≤ M ∧ ∀ t, ‖varCoeff DF γ a b t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_varCoeff hab hc).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  have hmem : max a (min b t) ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have heq : varCoeff DF γ a b t = varCoeff DF γ a b (max a (min b t)) := by
    simp only [varCoeff, clamp_eq hmem]
  rw [heq]; exact (hM _ hmem).trans (le_max_left _ _)

set_option maxSynthPendingDepth 2 in
lemma varSol_spec {DF : E → E →L[ℝ] E} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (fun t => DF (γ t)) (Icc a b)) :
    varSol DF γ a b a = 1 ∧ ∀ t ∈ Icc a b, HasDerivWithinAt (varSol DF γ a b)
      (varCoeff DF γ a b t (varSol DF γ a b t)) (Icc a b) t := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_varCoeff hab hc
  have h : ∃ J : ℝ → E →L[ℝ] E, J a = 1 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt J (varCoeff DF γ a b t (J t)) (Icc a b) t :=
    exists_linear_sol (continuous_varCoeff hab hc) hM0 hM hab 1
  simp only [varSol, h, ↓reduceDIte]
  exact Classical.choose_spec h

set_option maxSynthPendingDepth 2 in
lemma varSol_hasDerivWithinAt {DF : E → E →L[ℝ] E} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (fun t => DF (γ t)) (Icc a b)) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt (varSol DF γ a b) ((DF (γ t)).comp (varSol DF γ a b t)) (Ici t) t := by
  have := ((varSol_spec hab hc).2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)
  simpa [varCoeff, clamp_eq (Ico_subset_Icc_self ht)] using this

set_option maxSynthPendingDepth 2 in
lemma continuousOn_varSol {DF : E → E →L[ℝ] E} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (fun t => DF (γ t)) (Icc a b)) : ContinuousOn (varSol DF γ a b) (Icc a b) :=
  fun t ht => ((varSol_spec hab hc).2 t ht).continuousWithinAt

/-- `‖J t‖ ≤ exp (M (t - a))` when `‖DF (γ t)‖ ≤ M` on `[a, b]`. -/
lemma norm_varSol_le {DF : E → E →L[ℝ] E} {γ : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (fun t => DF (γ t)) (Icc a b)) (hM : ∀ t ∈ Icc a b, ‖DF (γ t)‖ ≤ M) :
    ∀ t ∈ Icc a b, ‖varSol DF γ a b t‖ ≤ Real.exp (M * (t - a)) := by
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 1) (K := M) (ε := 0)
    (continuousOn_varSol hab hc)
    (fun s hs => varSol_hasDerivWithinAt hab hc hs)
    (by rw [(varSol_spec hab hc).1]; exact ContinuousLinearMap.norm_id_le)
    (fun s hs => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
        (hM s (Ico_subset_Icc_self hs)) (norm_nonneg _))) t ht
  simpa [gronwallBound_ε0] using h

/-- **Continuity of the variational solution in the base curve.** If `DF ∘ γ₁` and `DF ∘ γ₂` are
`η`-close on `[a, b]` and bounded by `M`, then the principal solutions satisfy
`‖J₁ t - J₂ t‖ ≤ η e^{M (b - a)} (t - a) e^{M (t - a)}`. -/
lemma norm_varSol_sub_le {DF : E → E →L[ℝ] E} {γ₁ γ₂ : ℝ → E} {a b M η : ℝ} (hab : a ≤ b)
    (hM0 : 0 ≤ M) (hη : 0 ≤ η)
    (hc₁ : ContinuousOn (fun t => DF (γ₁ t)) (Icc a b))
    (hc₂ : ContinuousOn (fun t => DF (γ₂ t)) (Icc a b))
    (hM₁ : ∀ t ∈ Icc a b, ‖DF (γ₁ t)‖ ≤ M) (hM₂ : ∀ t ∈ Icc a b, ‖DF (γ₂ t)‖ ≤ M)
    (hclose : ∀ t ∈ Icc a b, ‖DF (γ₁ t) - DF (γ₂ t)‖ ≤ η) :
    ∀ t ∈ Icc a b, ‖varSol DF γ₁ a b t - varSol DF γ₂ a b t‖ ≤
      η * Real.exp (M * (b - a)) * (t - a) * Real.exp (M * (t - a)) := by
  intro t ht
  set M' : ℝ≥0 := ⟨M, hM0⟩
  have hlip : ∀ s ∈ Ico a b, LipschitzOnWith M'
      (fun X : E →L[ℝ] E => (DF (γ₂ s)).comp X) univ := by
    intro s hs
    refine (LipschitzWith.of_dist_le_mul fun X Y => ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM₂ s (Ico_subset_Icc_self hs)) (norm_nonneg _))
  have hb₁ := norm_varSol_le hab hc₁ hM₁
  have h := dist_le_of_approx_trajectories_ODE_of_mem (v := fun s X => (DF (γ₂ s)).comp X)
    (s := fun _ => univ) (K := M') (δ := 0) (εf := η * Real.exp (M * (b - a))) (εg := 0) hlip
    (continuousOn_varSol hab hc₁)
    (fun s hs => varSol_hasDerivWithinAt hab hc₁ hs)
    (fun s hs => by
      have hsI := Ico_subset_Icc_self hs
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine mul_le_mul (hclose s hsI) ((hb₁ s hsI).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
        hη
      exact mul_le_mul_of_nonneg_left (by linarith [hsI.2]) hM0)
    (fun _ _ => mem_univ _)
    (continuousOn_varSol hab hc₂)
    (fun s hs => varSol_hasDerivWithinAt hab hc₂ hs)
    (fun s hs => by simp)
    (fun _ _ => mem_univ _)
    (by rw [(varSol_spec hab hc₁).1, (varSol_spec hab hc₂).1, dist_self]) t ht
  rw [dist_eq_norm, add_zero] at h
  exact h.trans (gronwallBound_zero_le hM0 (by positivity))

omit [CompleteSpace E] in
lemma IsC1FieldOn.continuousOn {F : E → E} {DF : E → E →L[ℝ] E} {S : Set E} {Lf : ℝ≥0} {M : ℝ}
    (hF : IsC1FieldOn F DF S Lf M) : ContinuousOn DF S := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hF.ucont (ε / 2) (by positivity)
  exact ⟨δ, hδ, fun y hy hxy => by
    rw [dist_eq_norm] at hxy ⊢
    exact (h x hx y hy hxy.le).trans_lt (by linarith)⟩

/-- **`C¹` dependence of a flow on its initial point (forward), with the derivative named.**
For a `C¹` field on `S` and a flow family on an open set `P`, the map `q ↦ φ q t` has derivative
`varSol DF (φ q) a b t` at every `q ∈ P`, and this derivative is continuous in `q` on `P`. -/
theorem flow_hasFDerivAt_varSol {F : E → E} {DF : E → E →L[ℝ] E} {S : Set E} {Lf : ℝ≥0} {M : ℝ}
    (hF : IsC1FieldOn F DF S Lf M) {φ : E → ℝ → E} {P : Set E} (hPo : IsOpen P) {a b : ℝ}
    (hφ : IsFlowOn F φ P S a b) :
    ∀ t ∈ Icc a b, (∀ q ∈ P, HasFDerivAt (fun q => φ q t) (varSol DF (φ q) a b t) q) ∧
      ContinuousOn (fun q => varSol DF (φ q) a b t) P := by
  have hDFc : ContinuousOn DF S := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hF.ucont (ε / 2) (by positivity)
    exact ⟨δ, hδ, fun y hy hxy => by
      rw [dist_eq_norm] at hxy ⊢
      exact (h x hx y hy hxy.le).trans_lt (by linarith)⟩
  have hc : ∀ q ∈ P, ContinuousOn (fun t => DF (φ q t)) (Icc a b) := fun q hq =>
    hDFc.comp (hφ.cont q hq) (fun t ht => hφ.mem q hq t ht)
  have hMq : ∀ q ∈ P, ∀ t ∈ Icc a b, ‖DF (φ q t)‖ ≤ M := fun q hq t ht =>
    hF.bound _ (hφ.mem q hq t ht)
  intro t ht
  refine ⟨fun q hq => ?_, ?_⟩
  · exact hasFDerivAt_flow_forward hF.nonneg hF.lip hF.bound hF.rem (hPo.mem_nhds hq) hφ.init
      hφ.cont hφ.deriv hφ.mem (varSol_spec hφ.le (hc q hq)).1
      (continuousOn_varSol hφ.le (hc q hq))
      (fun s hs => varSol_hasDerivWithinAt hφ.le (hc q hq) hs) t ht
  · intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro c hc0
    set T := b - a
    have hT : 0 ≤ T := by simp only [T]; linarith [hφ.le]
    set D := Real.exp (M * T) * T * Real.exp (M * T) + 1
    have hD : 0 < D := by positivity
    obtain ⟨δ, hδ, hu⟩ := hF.ucont (c / (2 * D)) (by positivity)
    set KL := Real.exp (Lf * T)
    have hKL : 0 < KL := Real.exp_pos _
    refine ⟨δ / KL, by positivity, fun q hq hqp => ?_⟩
    rw [dist_eq_norm] at hqp ⊢
    have hdist : ∀ s ∈ Icc a b, ‖φ q s - φ p s‖ ≤ δ := by
      intro s hs
      have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => S) (K := Lf)
        (fun _ _ => hF.lip) (hφ.cont _ hq) (hφ.deriv _ hq)
        (fun s hs => hφ.mem _ hq s (Ico_subset_Icc_self hs))
        (hφ.cont _ hp) (hφ.deriv _ hp) (fun s hs => hφ.mem _ hp s (Ico_subset_Icc_self hs))
        (δ := ‖q - p‖) (by rw [hφ.init _ hq, hφ.init _ hp, dist_eq_norm]) s hs
      rw [dist_eq_norm] at this
      calc _ ≤ ‖q - p‖ * Real.exp (Lf * (s - a)) := this
        _ ≤ δ / KL * KL := by
          refine mul_le_mul hqp.le (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left (by simp only [T]; linarith [hs.2]) Lf.2
        _ = δ := div_mul_cancel₀ δ hKL.ne'
    have h := norm_varSol_sub_le (η := c / (2 * D)) hφ.le hF.nonneg (by positivity) (hc q hq)
      (hc p hp) (hMq q hq) (hMq p hp)
      (fun s hs => hu _ (hφ.mem _ hp s hs) _ (hφ.mem _ hq s hs) (hdist s hs)) t ht
    have htT : t - a ≤ T := by simp only [T]; linarith [ht.2]
    have hta : 0 ≤ t - a := by linarith [ht.1]
    calc _ ≤ c / (2 * D) * Real.exp (M * T) * (t - a) * Real.exp (M * (t - a)) := h
      _ ≤ c / (2 * D) * Real.exp (M * T) * T * Real.exp (M * T) := by
          have he := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT hF.nonneg)
          have h1 : 0 ≤ c / (2 * D) * Real.exp (M * T) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left htT h1) he (Real.exp_pos _).le
            (by positivity)
      _ = c / 2 * ((D - 1) / D) := by simp only [D]; field_simp; ring
      _ < c := by
          have : (D - 1) / D < 1 := by rw [div_lt_one hD]; linarith
          nlinarith

/-- **`C¹` dependence of a flow on its initial point (forward).** -/
theorem contDiffOn_one_flow {F : E → E} {DF : E → E →L[ℝ] E} {S : Set E} {Lf : ℝ≥0} {M : ℝ}
    (hF : IsC1FieldOn F DF S Lf M) {φ : E → ℝ → E} {P : Set E} (hPo : IsOpen P) {a b : ℝ}
    (hφ : IsFlowOn F φ P S a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiffOn ℝ 1 (fun q => φ q t) P := by
  obtain ⟨h1, h2⟩ := flow_hasFDerivAt_varSol hF hPo hφ t ht
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by simp, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun q => varSol DF (φ q) a b t, ⟨P, hPo.mem_nhds hq, h1⟩, ?_⟩
  exact contDiffAt_zero.2 ⟨P, hPo.mem_nhds hq, h2⟩

section Augmented

omit [CompleteSpace E]

/-- A `C²` field along `S`: `C¹` with a second derivative `D2F` of `DF`, bounded by `M2`,
uniform and uniformly continuous on `S`. -/
structure IsC2FieldOn (F : E → E) (DF : E → E →L[ℝ] E) (D2F : E → E →L[ℝ] E →L[ℝ] E) (S : Set E)
    (Lf : ℝ≥0) (M M2 : ℝ) : Prop where
  c1 : IsC1FieldOn F DF S Lf M
  nonneg2 : 0 ≤ M2
  bound2 : ∀ x ∈ S, ‖D2F x‖ ≤ M2
  rem2 : IsUniformFDerivOn DF D2F S
  ucont2 : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ ≤ δ → ‖D2F y - D2F x‖ ≤ ε

/-- The augmented (state, variational) field `(x, X) ↦ (F x, DF x ∘ X)`. -/
def augField (F : E → E) (DF : E → E →L[ℝ] E) (z : E × (E →L[ℝ] E)) : E × (E →L[ℝ] E) :=
  (F z.1, (DF z.1).comp z.2)

/-- The derivative of `augField`: `(dx, dX) ↦ (DF x dx, D2F x dx ∘ X + DF x ∘ dX)`. -/
noncomputable def augDeriv (DF : E → E →L[ℝ] E) (D2F : E → E →L[ℝ] E →L[ℝ] E)
    (z : E × (E →L[ℝ] E)) : (E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E)) :=
  ((DF z.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))).prod
    ((((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) z.2).comp
        ((ContinuousLinearMap.compL ℝ E E E).comp (D2F z.1))).comp
        (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))) +
      ((ContinuousLinearMap.compL ℝ E E E) (DF z.1)).comp
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)))

lemma augDeriv_apply (DF : E → E →L[ℝ] E) (D2F : E → E →L[ℝ] E →L[ℝ] E)
    (z w : E × (E →L[ℝ] E)) :
    augDeriv DF D2F z w = (DF z.1 w.1, (D2F z.1 w.1).comp z.2 + (DF z.1).comp w.2) := rfl

/-- A bounded map with a bounded uniform derivative on `S` is Lipschitz on `S`. -/
lemma exists_lipschitz_of_uniformFDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {Df : E → E →L[ℝ] V} {S : Set E} {B M2 : ℝ} (hrem : IsUniformFDerivOn f Df S)
    (hB : ∀ x ∈ S, ‖f x‖ ≤ B) (hM2 : ∀ x ∈ S, ‖Df x‖ ≤ M2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨δ, hδ, h⟩ := hrem 1 one_pos
  refine ⟨max (|M2| + 1) (2 * |B| / δ), le_max_of_le_left (by positivity), fun x hx y hy => ?_⟩
  by_cases hxy : ‖y - x‖ ≤ δ
  · have h1 := h x hx y hxy
    calc ‖f y - f x‖ = ‖(f y - f x - Df x (y - x)) + Df x (y - x)‖ := by abel_nf
      _ ≤ 1 * ‖y - x‖ + M2 * ‖y - x‖ := (norm_add_le _ _).trans (add_le_add h1
          (((Df x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM2 x hx) (norm_nonneg _))))
      _ ≤ (|M2| + 1) * ‖y - x‖ := by nlinarith [le_abs_self M2, norm_nonneg (y - x)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rw [not_le] at hxy
    calc ‖f y - f x‖ ≤ ‖f y‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ 2 * |B| := by linarith [hB x hx, hB y hy, le_abs_self B]
      _ = 2 * |B| / δ * δ := by field_simp
      _ ≤ 2 * |B| / δ * ‖y - x‖ := mul_le_mul_of_nonneg_left hxy.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

lemma comp_sub_comp (A B : E →L[ℝ] E) (X Y : E →L[ℝ] E) :
    A.comp X - B.comp Y = (A - B).comp X + B.comp (X - Y) := by
  ext v; simp

/-- The augmented field of a `C²` field is a `C¹` field on `S × closedBall 0 R`. -/
theorem isC1FieldOn_aug {F : E → E} {DF : E → E →L[ℝ] E} {D2F : E → E →L[ℝ] E →L[ℝ] E}
    {S : Set E} {Lf : ℝ≥0} {M M2 : ℝ} (hF : IsC2FieldOn F DF D2F S Lf M M2) {R : ℝ}
    (hR : 0 ≤ R) : ∃ LG : ℝ≥0, ∃ MG : ℝ,
      IsC1FieldOn (augField F DF) (augDeriv DF D2F) (S ×ˢ closedBall 0 R) LG MG := by
  have hM := hF.c1.nonneg
  have hM2 := hF.nonneg2
  obtain ⟨LD, hLD, hLDl⟩ := exists_lipschitz_of_uniformFDeriv hF.rem2 hF.c1.bound hF.bound2
  have hmem : ∀ z ∈ S ×ˢ closedBall (0 : E →L[ℝ] E) R, z.1 ∈ S ∧ ‖z.2‖ ≤ R := fun z hz =>
    ⟨hz.1, by simpa using hz.2⟩
  -- component bound for the second slot
  have hsnd : ∀ (x : E) (X : E →L[ℝ] E) (y : E) (Y : E →L[ℝ] E), ‖(DF y).comp Y - (DF x).comp X‖ ≤
      ‖DF y - DF x‖ * ‖Y‖ + ‖DF x‖ * ‖Y - X‖ := by
    intro x X y Y
    rw [comp_sub_comp]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _))
  refine ⟨⟨Lf + LD * R + M, by positivity⟩, 2 * M + M2 * R, ?_⟩
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · -- Lipschitz
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    obtain ⟨hz1, hz2⟩ := hmem z hz
    obtain ⟨hw1, hw2⟩ := hmem w hw
    rw [dist_eq_norm, dist_eq_norm]
    change _ ≤ ((Lf : ℝ) + LD * R + M) * _
    have h1 : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
    have h2 : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have := hF.c1.lip.dist_le_mul z.1 hz1 w.1 hw1
      rw [dist_eq_norm, dist_eq_norm] at this
      calc ‖(augField F DF z - augField F DF w).1‖ = ‖F z.1 - F w.1‖ := rfl
        _ ≤ Lf * ‖z.1 - w.1‖ := this
        _ ≤ (Lf + LD * R + M) * ‖z - w‖ := by
            have a1 := mul_le_mul_of_nonneg_left h1 Lf.coe_nonneg
            have a2 := mul_nonneg (mul_nonneg hLD hR) (norm_nonneg (z - w))
            have a3 := mul_nonneg hM (norm_nonneg (z - w))
            refine a1.trans ?_
            rw [add_mul, add_mul]
            linarith
    · have h3 := hsnd w.1 w.2 z.1 z.2
      have h4 := hLDl w.1 hw1 z.1 hz1
      have h5 := hF.c1.bound w.1 hw1
      calc ‖(augField F DF z - augField F DF w).2‖ = ‖(DF z.1).comp z.2 - (DF w.1).comp w.2‖ :=
            rfl
        _ ≤ ‖DF z.1 - DF w.1‖ * ‖z.2‖ + ‖DF w.1‖ * ‖z.2 - w.2‖ := h3
        _ ≤ (LD * ‖z.1 - w.1‖) * R + M * ‖z.2 - w.2‖ := by
            gcongr
        _ ≤ (Lf + LD * R + M) * ‖z - w‖ := by
            have a1 : LD * ‖z.1 - w.1‖ * R ≤ LD * R * ‖z - w‖ := by
              rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hLD hR)
            have a2 : M * ‖z.2 - w.2‖ ≤ M * ‖z - w‖ := mul_le_mul_of_nonneg_left h2 hM
            have a3 : 0 ≤ (Lf : ℝ) * ‖z - w‖ := mul_nonneg Lf.coe_nonneg (norm_nonneg _)
            nlinarith
  · -- bound
    intro z hz
    obtain ⟨hz1, hz2⟩ := hmem z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have h1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
    have h2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
    have hb := hF.c1.bound z.1 hz1
    have hb2 := hF.bound2 z.1 hz1
    rw [augDeriv_apply]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have hMR : 0 ≤ M2 * R := mul_nonneg hM2 hR
      refine ((DF z.1).le_opNorm _).trans ?_
      nlinarith [norm_nonneg w, norm_nonneg (DF z.1)]
    · calc ‖(D2F z.1 w.1).comp z.2 + (DF z.1).comp w.2‖
          ≤ ‖D2F z.1 w.1‖ * ‖z.2‖ + ‖DF z.1‖ * ‖w.2‖ := (norm_add_le _ _).trans
            (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _))
        _ ≤ (M2 * ‖w.1‖) * R + M * ‖w.2‖ := by
            gcongr
            exact ((D2F z.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
        _ ≤ (2 * M + M2 * R) * ‖w‖ := by
            nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_left h1 (mul_nonneg hM2 hR)]
  · -- uniform remainder
    intro ε hε
    obtain ⟨δ1, hδ1, h1⟩ := hF.c1.rem ε hε
    set ε' := min (ε / (2 * (R + 1))) 1
    have hε' : 0 < ε' := lt_min (by positivity) one_pos
    obtain ⟨δ2, hδ2, h2⟩ := hF.rem2 ε' hε'
    refine ⟨min (min δ1 δ2) (ε / (2 * (M2 + 1))), by positivity, fun z hz w hw => ?_⟩
    obtain ⟨hz1, hz2⟩ := hmem z hz
    have hw1 : ‖w.1 - z.1‖ ≤ ‖w - z‖ := norm_fst_le (w - z)
    have hw2 : ‖w.2 - z.2‖ ≤ ‖w - z‖ := norm_snd_le (w - z)
    have hδa : ‖w - z‖ ≤ δ1 := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδb : ‖w - z‖ ≤ δ2 := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hδc : ‖w - z‖ ≤ ε / (2 * (M2 + 1)) := hw.trans (min_le_right _ _)
    rw [augDeriv_apply]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact (h1 z.1 hz1 w.1 (hw1.trans hδa)).trans (mul_le_mul_of_nonneg_left hw1 hε.le)
    · have hr2 := h2 z.1 hz1 w.1 (hw1.trans hδb)
      have hb2 := hF.bound2 z.1 hz1
      have hε'1 : ε' ≤ 1 := min_le_right _ _
      have hε'2 : ε' * R ≤ ε / 2 := by
        have : ε' ≤ ε / (2 * (R + 1)) := min_le_left _ _
        calc ε' * R ≤ ε / (2 * (R + 1)) * R := mul_le_mul_of_nonneg_right this hR
          _ ≤ ε / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      have hDF : ‖DF w.1 - DF z.1‖ ≤ (M2 + 1) * ‖w.1 - z.1‖ := by
        calc ‖DF w.1 - DF z.1‖ = ‖(DF w.1 - DF z.1 - D2F z.1 (w.1 - z.1)) + D2F z.1 (w.1 - z.1)‖ :=
              by abel_nf
          _ ≤ ε' * ‖w.1 - z.1‖ + M2 * ‖w.1 - z.1‖ :=
              (norm_add_le _ _).trans (add_le_add hr2 (((D2F z.1).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))))
          _ ≤ (M2 + 1) * ‖w.1 - z.1‖ := by nlinarith [norm_nonneg (w.1 - z.1)]
      have hid : (DF w.1).comp w.2 - (DF z.1).comp z.2 -
          ((D2F z.1 (w.1 - z.1)).comp z.2 + (DF z.1).comp (w.2 - z.2)) =
          (DF w.1 - DF z.1 - D2F z.1 (w.1 - z.1)).comp z.2 +
            (DF w.1 - DF z.1).comp (w.2 - z.2) := by
        ext v; simp only [sub_apply, add_apply,
          ContinuousLinearMap.comp_apply, map_sub]; abel
      change ‖(DF w.1).comp w.2 - (DF z.1).comp z.2 -
          ((D2F z.1 (w.1 - z.1)).comp z.2 + (DF z.1).comp (w.2 - z.2))‖ ≤ ε * ‖w - z‖
      rw [hid]
      have hA : ‖(DF w.1 - DF z.1 - D2F z.1 (w.1 - z.1)).comp z.2‖ ≤ ε / 2 * ‖w - z‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc _ ≤ (ε' * ‖w.1 - z.1‖) * R :=
              mul_le_mul hr2 hz2 (norm_nonneg _) (by positivity)
          _ = (ε' * R) * ‖w.1 - z.1‖ := by ring
          _ ≤ ε / 2 * ‖w - z‖ := mul_le_mul hε'2 hw1 (norm_nonneg _) (by positivity)
      have hB : ‖(DF w.1 - DF z.1).comp (w.2 - z.2)‖ ≤ ε / 2 * ‖w - z‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc _ ≤ ((M2 + 1) * ‖w - z‖) * ‖w - z‖ :=
              mul_le_mul (hDF.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))) hw2
                (norm_nonneg _) (by positivity)
          _ ≤ ((M2 + 1) * (ε / (2 * (M2 + 1)))) * ‖w - z‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδc (by positivity))
                (norm_nonneg _)
          _ = ε / 2 * ‖w - z‖ := by field_simp
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ ε / 2 * ‖w - z‖ + ε / 2 * ‖w - z‖ := add_le_add hA hB
        _ = ε * ‖w - z‖ := by ring
  · -- uniform continuity of the derivative
    intro ε hε
    obtain ⟨δa, hδa, ha⟩ := hF.c1.ucont (ε / 4) (by positivity)
    obtain ⟨δb, hδb, hb⟩ := hF.ucont2 (ε / (4 * (R + 1))) (by positivity)
    refine ⟨min (min δa δb) (ε / (4 * (M2 + 1))), by positivity, fun z hz w hw hzw => ?_⟩
    obtain ⟨hz1, hz2⟩ := hmem z hz
    obtain ⟨hw1, hw2⟩ := hmem w hw
    have h1 : ‖w.1 - z.1‖ ≤ ‖w - z‖ := norm_fst_le (w - z)
    have h2 : ‖w.2 - z.2‖ ≤ ‖w - z‖ := norm_snd_le (w - z)
    have hA := ha z.1 hz1 w.1 hw1 (h1.trans (hzw.trans ((min_le_left _ _).trans
      (min_le_left _ _))))
    have hB := hb z.1 hz1 w.1 hw1 (h1.trans (hzw.trans ((min_le_left _ _).trans
      (min_le_right _ _))))
    have hC : ‖w.2 - z.2‖ ≤ ε / (4 * (M2 + 1)) := h2.trans (hzw.trans (min_le_right _ _))
    have hb2 := hF.bound2 z.1 hz1
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    rw [sub_apply, augDeriv_apply, augDeriv_apply]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · change ‖DF w.1 v.1 - DF z.1 v.1‖ ≤ ε * ‖v‖
      rw [← sub_apply]
      refine ((DF w.1 - DF z.1).le_opNorm _).trans ?_
      nlinarith [norm_nonneg v, norm_nonneg (DF w.1 - DF z.1)]
    · change ‖(D2F w.1 v.1).comp w.2 + (DF w.1).comp v.2 -
          ((D2F z.1 v.1).comp z.2 + (DF z.1).comp v.2)‖ ≤ ε * ‖v‖
      have hid : (D2F w.1 v.1).comp w.2 + (DF w.1).comp v.2 -
          ((D2F z.1 v.1).comp z.2 + (DF z.1).comp v.2) =
          ((D2F w.1 - D2F z.1) v.1).comp w.2 + (D2F z.1 v.1).comp (w.2 - z.2) +
            (DF w.1 - DF z.1).comp v.2 := by
        ext u; simp only [sub_apply, add_apply,
          ContinuousLinearMap.comp_apply, map_sub]; abel
      rw [hid]
      have e1 : ‖((D2F w.1 - D2F z.1) v.1).comp w.2‖ ≤ ε / 4 * ‖v‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc _ ≤ (ε / (4 * (R + 1)) * ‖v‖) * R :=
              mul_le_mul (((D2F w.1 - D2F z.1).le_opNorm _).trans
                (mul_le_mul hB hv1 (norm_nonneg _) (by positivity))) hw2 (norm_nonneg _)
                (by positivity)
          _ ≤ ε / 4 * ‖v‖ := by
              have : ε / (4 * (R + 1)) * R ≤ ε / 4 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              nlinarith [norm_nonneg v]
      have e2 : ‖(D2F z.1 v.1).comp (w.2 - z.2)‖ ≤ ε / 4 * ‖v‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc _ ≤ (M2 * ‖v‖) * (ε / (4 * (M2 + 1))) :=
              mul_le_mul (((D2F z.1).le_opNorm _).trans
                (mul_le_mul hb2 hv1 (norm_nonneg _) hM2)) hC (norm_nonneg _) (by positivity)
          _ ≤ ε / 4 * ‖v‖ := by
              have : M2 * (ε / (4 * (M2 + 1))) ≤ ε / 4 := by
                rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              nlinarith [norm_nonneg v]
      have e3 : ‖(DF w.1 - DF z.1).comp v.2‖ ≤ ε / 4 * ‖v‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hA hv2 (norm_nonneg _) (by positivity))
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ ‖((D2F w.1 - D2F z.1) v.1).comp w.2‖ + ‖(D2F z.1 v.1).comp (w.2 - z.2)‖ +
              ‖(DF w.1 - DF z.1).comp v.2‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ε / 4 * ‖v‖ + ε / 4 * ‖v‖ + ε / 4 * ‖v‖ := by gcongr
        _ ≤ ε * ‖v‖ := by nlinarith [norm_nonneg v]

end Augmented

section Second

/-- **`C²` dependence of a flow on its initial point (forward).** For a `C²` field on `S` and a
flow family on an open set `P`, `q ↦ φ q t` is `C²` on `P` for every `t ∈ [a, b]`. The proof runs
the `C¹` theorem on the augmented field `(x, X) ↦ (F x, DF x ∘ X)`, whose flow is
`(q, X) ↦ (φ q t, J_q t ∘ X)`. -/
theorem contDiffOn_two_flow {F : E → E} {DF : E → E →L[ℝ] E} {D2F : E → E →L[ℝ] E →L[ℝ] E}
    {S : Set E} {Lf : ℝ≥0} {M M2 : ℝ} (hF : IsC2FieldOn F DF D2F S Lf M M2) {φ : E → ℝ → E}
    {P : Set E} (hPo : IsOpen P) {a b : ℝ} (hφ : IsFlowOn F φ P S a b) {t : ℝ}
    (ht : t ∈ Icc a b) : ContDiffOn ℝ 2 (fun q => φ q t) P := by
  have hM := hF.c1.nonneg
  set R := 2 * Real.exp (M * (b - a))
  have hR : 0 ≤ R := by positivity
  obtain ⟨LG, MG, hG⟩ := isC1FieldOn_aug hF hR
  have hc : ∀ q ∈ P, ContinuousOn (fun t => DF (φ q t)) (Icc a b) := fun q hq =>
    hF.c1.continuousOn.comp (hφ.cont q hq) (fun t ht => hφ.mem q hq t ht)
  set P' : Set (E × (E →L[ℝ] E)) := P ×ˢ ball 0 2
  have hP'o : IsOpen P' := hPo.prod isOpen_ball
  set Ψ : E × (E →L[ℝ] E) → ℝ → E × (E →L[ℝ] E) :=
    fun z s => (φ z.1 s, (varSol DF (φ z.1) a b s).comp z.2)
  have hΨ : IsFlowOn (augField F DF) Ψ P' (S ×ˢ closedBall 0 R) a b := by
    refine ⟨hφ.le, ?_, ?_, ?_, ?_⟩
    · rintro ⟨q, X⟩ ⟨hq, -⟩
      simp only [Ψ, hφ.init q hq, (varSol_spec hφ.le (hc q hq)).1]
      rfl
    · rintro ⟨q, X⟩ ⟨hq, -⟩
      exact (hφ.cont q hq).prodMk
        ((continuousOn_varSol hφ.le (hc q hq)).clm_comp continuousOn_const)
    · rintro ⟨q, X⟩ ⟨hq, -⟩ s hs
      have h2 := (varSol_hasDerivWithinAt hφ.le (hc q hq) hs).clm_comp
        (hasDerivWithinAt_const s (Ici s) X)
      have := (hφ.deriv q hq s hs).prodMk h2
      simp only [ContinuousLinearMap.comp_zero, add_zero] at this
      have hv : augField F DF (Ψ (q, X) s) = (F (φ q s),
          ((DF (φ q s)).comp (varSol DF (φ q) a b s)).comp X) :=
        Prod.ext rfl (ContinuousLinearMap.comp_assoc _ _ _).symm
      rw [hv]; exact this
    · rintro ⟨q, X⟩ ⟨hq, hX⟩ s hs
      refine ⟨hφ.mem q hq s hs, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have hX' : ‖X‖ ≤ 2 := by simpa using (mem_ball.1 hX).le
      have hJ := norm_varSol_le hφ.le (hc q hq) (fun t ht => hF.c1.bound _ (hφ.mem q hq t ht)) s hs
      calc ‖(varSol DF (φ q) a b s).comp X‖ ≤ ‖varSol DF (φ q) a b s‖ * ‖X‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Real.exp (M * (s - a)) * 2 := mul_le_mul hJ hX' (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ R := by
            simp only [R]; rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM)) (by norm_num)
  have hΨ1 := contDiffOn_one_flow hG hP'o hΨ ht
  have hemb : ContDiffOn ℝ 1 (fun q : E => (q, (1 : E →L[ℝ] E))) P :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hmaps : MapsTo (fun q : E => (q, (1 : E →L[ℝ] E))) P P' := fun q hq =>
    ⟨hq, by
      rw [mem_ball, dist_zero_right]
      exact ContinuousLinearMap.norm_id_le.trans_lt (by norm_num)⟩
  have hJ1 : ContDiffOn ℝ 1 (fun q => varSol DF (φ q) a b t) P := by
    have := (contDiff_snd.contDiffOn.comp (hΨ1.comp hemb hmaps) (mapsTo_univ _ _))
    refine this.congr fun q hq => ?_
    ext v; rfl
  obtain ⟨h1, -⟩ := flow_hasFDerivAt_varSol hF.c1 hPo hφ t ht
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨fun q => varSol DF (φ q) a b t, ⟨P, hPo.mem_nhds hq, h1⟩,
    by simpa using hJ1.contDiffAt (hPo.mem_nhds hq)⟩

end Second

section Bridge

omit [CompleteSpace E]

/-- **Uniform first-order data from `C¹` near a compact set.** If `f` is `C¹` on an open `U`,
`C ⊆ U` is compact and every `x ∈ S` has `closedBall x δ ⊆ C`, then on `S` the derivative
`fderiv ℝ f` is uniform and uniformly continuous, and `f`, `fderiv ℝ f` are bounded. -/
theorem uniform_data_of_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {U C S : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hC : IsCompact C)
    (hCU : C ⊆ U) {δ : ℝ} (hδ : 0 < δ) (hSC : ∀ x ∈ S, closedBall x δ ⊆ C) :
    IsUniformFDerivOn f (fderiv ℝ f) S ∧
      (∀ ε > 0, ∃ η > 0, ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ ≤ η →
        ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ε) ∧
      (∃ B, ∀ x ∈ S, ‖f x‖ ≤ B) ∧
      (∃ M, 0 ≤ M ∧ ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ M) := by
  have hsub : S ⊆ C := fun x hx => hSC x hx (mem_closedBall_self hδ.le)
  have hdc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have huc := (hC.uniformContinuousOn_of_continuous (hdc.mono hCU))
  rw [Metric.uniformContinuousOn_iff_le] at huc
  have hdiff : ∀ z ∈ U, HasFDerivAt f (fderiv ℝ f z) z := fun z hz =>
    ((hf.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨η, hη, h⟩ := huc ε hε
    refine ⟨min δ η, lt_min hδ hη, fun x hx y hy => ?_⟩
    have hxB : x ∈ closedBall x (min δ η) := mem_closedBall_self (le_min hδ.le hη.le)
    have hyB : y ∈ closedBall x (min δ η) := by rw [mem_closedBall, dist_eq_norm]; exact hy
    have hBsub : closedBall x (min δ η) ⊆ C :=
      (closedBall_subset_closedBall (min_le_left _ _)).trans (hSC x hx)
    refine (convex_closedBall x (min δ η)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f' := fderiv ℝ f) (fun z hz => (hdiff z (hCU (hBsub hz))).hasFDerivWithinAt)
      (fun z hz => ?_) hxB hyB
    have := h x (hsub hx) z (hBsub hz) (by
      rw [dist_comm]; exact (mem_closedBall.1 hz).trans (min_le_right _ _))
    rwa [dist_eq_norm, norm_sub_rev] at this
  · intro ε hε
    obtain ⟨η, hη, h⟩ := huc ε hε
    refine ⟨η, hη, fun x hx y hy hxy => ?_⟩
    have := h x (hsub hx) y (hsub hy) (by rw [dist_eq_norm, norm_sub_rev]; exact hxy)
    rwa [dist_eq_norm, norm_sub_rev] at this
  · obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hf.continuousOn.mono hCU)
    exact ⟨B, fun x hx => hB x (hsub hx)⟩
  · obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hdc.mono hCU)
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x (hsub hx)).trans (le_max_left _ _)⟩

/-- **A `C²` field on an open set is a `C²` field in the uniform sense on `S`**, whenever the
`δ`-balls around `S` lie in a compact `C ⊆ U`. -/
theorem exists_isC2FieldOn_of_contDiffOn {F : E → E} {U C S : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) (hC : IsCompact C) (hCU : C ⊆ U) {δ : ℝ} (hδ : 0 < δ)
    (hSC : ∀ x ∈ S, closedBall x δ ⊆ C) :
    ∃ Lf : ℝ≥0, ∃ M M2 : ℝ, IsC2FieldOn F (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F)) S Lf M M2 := by
  obtain ⟨r1, u1, ⟨B, hB⟩, ⟨M, hM0, hM⟩⟩ :=
    uniform_data_of_contDiffOn hU (hF.of_le (by norm_num)) hC hCU hδ hSC
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
    (hF.fderiv_of_isOpen hU (m := 1) (by norm_num))
  obtain ⟨r2, u2, -, ⟨M2, hM20, hM2⟩⟩ := uniform_data_of_contDiffOn hU hF1 hC hCU hδ hSC
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_of_uniformFDeriv r1 hB hM
  refine ⟨⟨L, hL0⟩, M, M2, ⟨⟨hM0, ?_, hM, r1, u1⟩, hM20, hM2, r2, u2⟩⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact hL y hy x hx

end Bridge

section Joint

/-- **Joint `C²` dependence of a two-sided flow on initial point and time.** Let `F` be `C²` on an
open `U`, let `S` have its `δ`-balls inside a compact `C ⊆ U`, and let `φ q` solve `x' = F x` on
`(-T, T)` with `φ q 0 = q` and values in `S`, for every `q` in an open set `P`. Then
`(q, t) ↦ φ q t` is `C²` on `P × (-T, T)`. The proof runs `contDiffOn_two_flow` on the rescaled
field `(x, σ) ↦ (σ • F x, 0)` over the unit time interval, whose flow at time `1` is
`(q, σ) ↦ (φ q σ, σ)`. -/
theorem contDiffOn_two_flow_joint {F : E → E} {U C S : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) (hC : IsCompact C) (hCU : C ⊆ U) {δ : ℝ} (hδ : 0 < δ)
    (hSC : ∀ x ∈ S, closedBall x δ ⊆ C) {φ : E → ℝ → E} {P : Set E} (hPo : IsOpen P) {T : ℝ}
    (h0 : ∀ q ∈ P, φ q 0 = q)
    (hd : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T, HasDerivAt (φ q) (F (φ q s)) s)
    (hS : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T, φ q s ∈ S) :
    ContDiffOn ℝ 2 (fun z : E × ℝ => φ z.1 z.2) (P ×ˢ Ioo (-T) T) := by
  set Fs : E × ℝ → E × ℝ := fun z => (z.2 • F z.1, 0)
  have hUs : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hFs : ContDiffOn ℝ 2 Fs (U ×ˢ univ) :=
    (contDiff_snd.contDiffOn.smul (hF.comp contDiff_fst.contDiffOn
      (fun z (hz : z ∈ U ×ˢ (univ : Set ℝ)) => hz.1))).prodMk contDiffOn_const
  set S' : Set (E × ℝ) := S ×ˢ Icc (-T) T
  set C' : Set (E × ℝ) := C ×ˢ Icc (-T - δ) (T + δ)
  have hC' : IsCompact C' := hC.prod isCompact_Icc
  have hC'U : C' ⊆ U ×ˢ univ := fun z hz => ⟨hCU hz.1, mem_univ _⟩
  have hSC' : ∀ z ∈ S', closedBall z δ ⊆ C' := by
    rintro ⟨x, σ⟩ ⟨hx, hσ⟩
    rw [← closedBall_prod_same]
    refine prod_mono (hSC x hx) ?_
    rw [Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by linarith [hσ.1]) (by linarith [hσ.2])
  obtain ⟨Lf, M, M2, hG⟩ := exists_isC2FieldOn_of_contDiffOn hUs hFs hC' hC'U hδ hSC'
  have hmem : ∀ σ ∈ Ioo (-T) T, ∀ τ ∈ Icc (0 : ℝ) 1, σ * τ ∈ Ioo (-T) T := by
    intro σ hσ τ hτ
    have hT : 0 < T := by linarith [hσ.1, hσ.2]
    constructor <;> nlinarith [hσ.1, hσ.2, hτ.1, hτ.2]
  set ψ : E × ℝ → ℝ → E × ℝ := fun z τ => (φ z.1 (z.2 * τ), z.2)
  have hψd : ∀ z ∈ P ×ˢ Ioo (-T) T, ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (ψ z) (Fs (ψ z τ)) τ := by
    rintro ⟨q, σ⟩ ⟨hq, hσ⟩ τ hτ
    have h1 : HasDerivAt (fun τ => φ q (σ * τ)) (σ • F (φ q (σ * τ))) τ := by
      have := (hd q hq (σ * τ) (hmem σ hσ τ hτ)).scomp τ ((hasDerivAt_id τ).const_mul σ)
      simpa [Function.comp_def] using this
    exact h1.prodMk (hasDerivAt_const τ σ)
  have hψ : IsFlowOn Fs ψ (P ×ˢ Ioo (-T) T) S' 0 1 := by
    refine ⟨zero_le_one, ?_, ?_, ?_, ?_⟩
    · rintro ⟨q, σ⟩ ⟨hq, -⟩; simp [ψ, h0 q hq]
    · intro z hz τ hτ
      exact (hψd z hz τ hτ).continuousAt.continuousWithinAt
    · intro z hz τ hτ
      exact (hψd z hz τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt
    · rintro ⟨q, σ⟩ ⟨hq, hσ⟩ τ hτ
      exact ⟨hS q hq _ (hmem σ hσ τ hτ), hσ.1.le, hσ.2.le⟩
  have h2 := contDiffOn_two_flow hG (hPo.prod isOpen_Ioo) hψ
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  refine (contDiff_fst.contDiffOn.comp h2 (mapsTo_univ _ _)).congr fun z hz => ?_
  simp [ψ]

end Joint

end MathlibExt.Analysis.ODE.FlowContDiffDependence
