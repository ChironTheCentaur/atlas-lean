/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.Limit
public import MathlibExt.GameTheory.MFGUniqueness.MaxPrinciple

/-!
# Lasry–Lions uniqueness for the MFG system, from the named time-regularity hypothesis

The Lasry–Lions argument (Cardaliaguet, *Notes on Mean Field Games*, Theorem 3.6), with the one
step that needs joint space-time regularity, Fubini for `∂ₜ((u₁ - u₂)(m₁ - m₂))` on compact sets,
taken from the named hypothesis `TimeDerivLocallyIntegrable` on `u₁, m₁, u₂, m₂`.

The main result is `isMFGClassicalSolution_unique_of_timeDerivLocallyIntegrable`: the hypotheses of
`MeanFieldGameSystemWanted.isMFGClassicalSolution_unique` verbatim, plus the named hypothesis for
the four functions.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Interval
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}
variable {F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ} {m₀ : (Fin d → ℝ) → ℝ} {T : ℝ}

/-- `∫ (m₁ - m₂)(·, t) g = ∫ g dμ₁ t - ∫ g dμ₂ t` for bounded continuous `g`. -/
theorem integral_sub_density_mul {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ}
    {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) {t : ℝ} (ht : t ∈ Icc 0 T)
    {g : (Fin d → ℝ) → ℝ} {c : ℝ} (hg : Continuous g) (hgb : ∀ x, |g x| ≤ c) :
    ∫ x, (m₁ x t - m₂ x t) * g x =
      (∫ x, g x ∂(μ₁ t : Measure (Fin d → ℝ))) - ∫ x, g x ∂(μ₂ t : Measure (Fin d → ℝ)) := by
  obtain ⟨i1, -, e1⟩ := sol_density h₁ ht
  obtain ⟨i2, -, e2⟩ := sol_density h₂ ht
  have n1 := (h₁.2.2.2.2.1 t ht).1
  have n2 := (h₂.2.2.2.2.1 t ht).1
  have j1 : Integrable fun x => m₁ x t * g x :=
    integrable_of_le_mul (S := fun x => m₁ x t) (c := c)
      ((continuous_of_continuousOn_prod h₁.2.1 ht).mul hg) i1 fun x => by
        rw [abs_mul, abs_of_nonneg (n1 x)]
        have := mul_le_mul_of_nonneg_left (hgb x) (n1 x)
        linarith
  have j2 : Integrable fun x => m₂ x t * g x :=
    integrable_of_le_mul (S := fun x => m₂ x t) (c := c)
      ((continuous_of_continuousOn_prod h₂.2.1 ht).mul hg) i2 fun x => by
        rw [abs_mul, abs_of_nonneg (n2 x)]
        have := mul_le_mul_of_nonneg_left (hgb x) (n2 x)
        linarith
  rw [e1, e2, ← integral_sub j1 j2]
  congr 1
  funext x
  ring

/-- Equal measures give equal (continuous) densities. -/
theorem sol_m_eq_of_mu_eq {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ}
    {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hμ : μ₁ t = μ₂ t) (x : Fin d → ℝ) : m₁ x t = m₂ x t := by
  obtain ⟨n1, e1, -⟩ := h₁.2.2.2.2.1 t ht
  obtain ⟨n2, e2, -⟩ := h₂.2.2.2.2.1 t ht
  have c1 := continuous_of_continuousOn_prod h₁.2.1 ht
  have c2 := continuous_of_continuousOn_prod h₂.2.1 ht
  have hw : volume.withDensity (fun x => ENNReal.ofReal (m₁ x t)) =
      volume.withDensity (fun x => ENNReal.ofReal (m₂ x t)) := by
    rw [← e1, ← e2, hμ]
  have a1 : AEMeasurable (fun x => ENNReal.ofReal (m₁ x t)) :=
    (ENNReal.measurable_ofReal.comp c1.measurable).aemeasurable
  have a2 : AEMeasurable (fun x => ENNReal.ofReal (m₂ x t)) :=
    (ENNReal.measurable_ofReal.comp c2.measurable).aemeasurable
  have k1 : Continuous fun x => ENNReal.ofReal (m₁ x t) := ENNReal.continuous_ofReal.comp c1
  have k2 : Continuous fun x => ENNReal.ofReal (m₂ x t) := ENNReal.continuous_ofReal.comp c2
  have := (Continuous.ae_eq_iff_eq volume k1 k2).mp
    ((withDensity_eq_iff_of_sigmaFinite a1 a2).mp hw)
  exact (ENNReal.ofReal_eq_ofReal_iff (n1 x) (n2 x)).mp (congrFun this x)

/-- `∑ (∂ᵢ(U₁ - U₂))` commutes with the difference for `C²` functions. -/
theorem divergence_grad_sub {U1 U2 : (Fin d → ℝ) → ℝ} (h1 : ContDiff ℝ 2 U1)
    (h2 : ContDiff ℝ 2 U2) (x : Fin d → ℝ) :
    divergence (grad fun y => U1 y - U2 y) x = divergence (grad U1) x - divergence (grad U2) x := by
  simp only [divergence, grad]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun z => pderiv i (fun y => U1 y - U2 y) z) = fun z => pderiv i U1 z - pderiv i U2 z :=
    funext fun z => pderiv_sub' i ((h1.differentiable (by norm_num)) z)
      ((h2.differentiable (by norm_num)) z)
  rw [e]
  exact pderiv_sub' i ((contDiff_pderiv (n := 1) i h1).differentiable (by norm_num) x)
    ((contDiff_pderiv (n := 1) i h2).differentiable (by norm_num) x)

section

variable {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ} {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
  {B C₀ : ℝ}

/-- The extra facts on `F` and `G` that the monotonicity step uses. -/
structure MonoHyp (F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ) (T : ℝ)
    (μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)) (C₀ : ℝ) : Prop where
  hFpos : ∀ s ∈ Ioo 0 T, μ₁ s ≠ μ₂ s →
    0 < (∫ x, (F x (μ₁ s) - F x (μ₂ s)) ∂(μ₁ s : Measure (Fin d → ℝ))) -
      ∫ x, (F x (μ₁ s) - F x (μ₂ s)) ∂(μ₂ s : Measure (Fin d → ℝ))
  hG₁ : Continuous fun y => G y (μ₁ T)
  hG₂ : Continuous fun y => G y (μ₂ T)
  hGb₁ : ∀ x, |G x (μ₁ T)| ≤ C₀
  hGb₂ : ∀ x, |G x (μ₂ T)| ≤ C₀
  hGnn : 0 ≤ (∫ x, (G x (μ₁ T) - G x (μ₂ T)) ∂(μ₁ T : Measure (Fin d → ℝ))) -
      ∫ x, (G x (μ₁ T) - G x (μ₂ T)) ∂(μ₂ T : Measure (Fin d → ℝ))

theorem PairHyp.energyK_nonneg (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    (Q : MonoHyp F G T μ₁ μ₂ C₀) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    0 ≤ energyK F m₁ m₂ μ₁ μ₂ s ∧ (μ₁ s ≠ μ₂ s → 0 < energyK F m₁ m₂ μ₁ μ₂ s) := by
  have hpos : μ₁ s ≠ μ₂ s → 0 < energyK F m₁ m₂ μ₁ μ₂ s := fun hne => by
    rw [energyK, integral_sub_density_mul P.h₁ P.h₂ (Ioo_subset_Icc_self hs)
      (g := fun y => F y (μ₁ s) - F y (μ₂ s)) ((P.hF₁ s hs).sub (P.hF₂ s hs)) (c := 2 * C₀)
      (fun x => (abs_sub _ _).trans (by linarith [P.hFb₁ s hs x, P.hFb₂ s hs x]))]
    exact Q.hFpos s hs hne
  refine ⟨?_, hpos⟩
  by_cases h : μ₁ s = μ₂ s
  · simp [energyK, h]
  · exact (hpos h).le

theorem energyJ_nonneg (s : ℝ) (hn₁ : ∀ x, 0 ≤ m₁ x s) (hn₂ : ∀ x, 0 ≤ m₂ x s) :
    0 ≤ energyJ u₁ m₁ u₂ m₂ s :=
  integral_nonneg fun x => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (div_nonneg (add_nonneg (hn₁ x) (hn₂ x)) zero_le_two) (sq_nonneg _)

theorem PairHyp.KJ_nonneg (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    (Q : MonoHyp F G T μ₁ μ₂ C₀) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    0 ≤ energyK F m₁ m₂ μ₁ μ₂ s + energyJ u₁ m₁ u₂ m₂ s :=
  add_nonneg (P.energyK_nonneg Q hs).1 (energyJ_nonneg s (P.h₁.2.2.2.2.1 s
    (Ioo_subset_Icc_self hs)).1 (P.h₂.2.2.2.2.1 s (Ioo_subset_Icc_self hs)).1)

theorem PairHyp.energyPhiLim_zero (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀) :
    energyPhiLim u₁ m₁ u₂ m₂ 0 = 0 := by
  simp [energyPhiLim, P.h₁.2.2.2.2.2.2.2.1, P.h₂.2.2.2.2.2.2.2.1]

theorem PairHyp.energyPhiLim_T_nonneg (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    (Q : MonoHyp F G T μ₁ μ₂ C₀) (hT : 0 ≤ T) : 0 ≤ energyPhiLim u₁ m₁ u₂ m₂ T := by
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have e : energyPhiLim u₁ m₁ u₂ m₂ T =
      ∫ x, (m₁ x T - m₂ x T) * (G x (μ₁ T) - G x (μ₂ T)) := by
    rw [energyPhiLim]
    congr 1
    funext x
    rw [P.h₁.2.2.2.2.2.2.2.2 x, P.h₂.2.2.2.2.2.2.2.2 x]
    ring
  rw [e, integral_sub_density_mul P.h₁ P.h₂ hTT (g := fun y => G y (μ₁ T) - G y (μ₂ T))
    (Q.hG₁.sub Q.hG₂) (c := 2 * C₀)
    (fun x => (abs_sub _ _).trans (by linarith [Q.hGb₁ x, Q.hGb₂ x]))]
  exact Q.hGnn

/-- `Φ` is antitone on `(0, T)`. -/
theorem PairHyp.energyPhiLim_antitone (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    (Q : MonoHyp F G T μ₁ μ₂ C₀) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    energyPhiLim u₁ m₁ u₂ m₂ b ≤ energyPhiLim u₁ m₁ u₂ m₂ a := by
  obtain ⟨-, he⟩ := P.energyPhiLim_sub_eq ha hab hb
  have e : (fun s => -energyK F m₁ m₂ μ₁ μ₂ s - energyJ u₁ m₁ u₂ m₂ s) =
      fun s => -(energyK F m₁ m₂ μ₁ μ₂ s + energyJ u₁ m₁ u₂ m₂ s) := funext fun s => by ring
  rw [e, intervalIntegral.integral_neg] at he
  have := intervalIntegral.integral_nonneg hab (μ := volume)
    (f := fun s => energyK F m₁ m₂ μ₁ μ₂ s + energyJ u₁ m₁ u₂ m₂ s)
    fun s hs => P.KJ_nonneg Q ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  linarith

/-- `Φ = 0` on `(0, T)`. -/
theorem PairHyp.energyPhiLim_eq_zero (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    (Q : MonoHyp F G T μ₁ μ₂ C₀) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    energyPhiLim u₁ m₁ u₂ m₂ t = 0 := by
  have hT : 0 < T := ht.1.trans ht.2
  have hc := P.continuousOn_energyPhiLim
  have hle : energyPhiLim u₁ m₁ u₂ m₂ t ≤ 0 := by
    have := left_nhdsWithin_Ioo_neBot ht.1
    have h0 : Tendsto (energyPhiLim u₁ m₁ u₂ m₂) (𝓝[Ioo 0 t] 0)
        (𝓝 (energyPhiLim u₁ m₁ u₂ m₂ 0)) :=
      ((hc 0 ⟨le_rfl, hT.le⟩).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2.le))).tendsto
    rw [← P.energyPhiLim_zero]
    exact ge_of_tendsto h0 (eventually_nhdsWithin_of_forall fun a ha =>
      P.energyPhiLim_antitone Q ha.1 ha.2.le ht.2)
  have hge : energyPhiLim u₁ m₁ u₂ m₂ T ≤ energyPhiLim u₁ m₁ u₂ m₂ t := by
    have := right_nhdsWithin_Ioo_neBot ht.2
    have hTl : Tendsto (energyPhiLim u₁ m₁ u₂ m₂) (𝓝[Ioo t T] T)
        (𝓝 (energyPhiLim u₁ m₁ u₂ m₂ T)) :=
      ((hc T ⟨hT.le, le_rfl⟩).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht.1.le le_rfl))).tendsto
    exact le_of_tendsto hTl (eventually_nhdsWithin_of_forall fun b hb =>
      P.energyPhiLim_antitone Q ht.1 hb.1.le hb.2)
  linarith [P.energyPhiLim_T_nonneg Q hT.le]

/-- `μ₁ s = μ₂ s` for a.e. `s ∈ (a, b]`, `0 < a ≤ b < T`. -/
theorem PairHyp.ae_mu_eq (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    (Q : MonoHyp F G T μ₁ μ₂ C₀) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    ∀ᵐ s ∂(volume.restrict (Ioc a b)), μ₁ s = μ₂ s := by
  obtain ⟨hint, he⟩ := P.energyPhiLim_sub_eq ha hab hb
  rw [P.energyPhiLim_eq_zero Q ⟨ha.trans_le hab, hb⟩,
    P.energyPhiLim_eq_zero Q ⟨ha, hab.trans_lt hb⟩, sub_self] at he
  have e : (fun s => -energyK F m₁ m₂ μ₁ μ₂ s - energyJ u₁ m₁ u₂ m₂ s) =
      fun s => -(energyK F m₁ m₂ μ₁ μ₂ s + energyJ u₁ m₁ u₂ m₂ s) := funext fun s => by ring
  rw [e, intervalIntegral.integral_neg] at he
  rw [e] at hint
  have hint' : IntervalIntegrable
      (fun s => energyK F m₁ m₂ μ₁ μ₂ s + energyJ u₁ m₁ u₂ m₂ s) volume a b := by
    convert hint.neg using 1
    funext s
    simp
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)]
      (fun s => energyK F m₁ m₂ μ₁ μ₂ s + energyJ u₁ m₁ u₂ m₂ s) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      P.KJ_nonneg Q ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
  have h0 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab hnn hint').mp
    (by linarith)
  filter_upwards [h0, ae_restrict_mem measurableSet_Ioc] with s h1 hs
  have hs' : s ∈ Ioo 0 T := ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
  by_contra hne
  have hK := (P.energyK_nonneg Q hs').2 hne
  have hJ := energyJ_nonneg (u₁ := u₁) (u₂ := u₂) s (P.h₁.2.2.2.2.1 s
    (Ioo_subset_Icc_self hs')).1 (P.h₂.2.2.2.2.1 s (Ioo_subset_Icc_self hs')).1
  have : energyK F m₁ m₂ μ₁ μ₂ s + energyJ u₁ m₁ u₂ m₂ s = 0 := h1
  linarith

/-- `m₁ = m₂` on `ℝᵈ × [0, T]`. -/
theorem PairHyp.m_eq (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    (Q : MonoHyp F G T μ₁ μ₂ C₀) (hT : 0 < T) (x : Fin d → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    m₁ x t = m₂ x t := by
  by_contra hne
  have hev : ∀ᶠ s in 𝓝[Icc 0 T] t, m₁ x s ≠ m₂ x s := by
    have h := ((tendsto_slice P.h₁.2.1 x ht).sub (tendsto_slice P.h₂.2.1 x ht)).eventually_ne
      (sub_ne_zero.mpr hne)
    exact h.mono fun s hs heq => hs (by rw [heq, sub_self])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set lo := max (t - ε / 2) 0 with hlo
  set hi := min (t + ε / 2) T with hhi
  have hlo1 : t - ε / 2 ≤ lo := le_max_left _ _
  have hlo2 : 0 ≤ lo := le_max_right _ _
  have hhi1 : hi ≤ t + ε / 2 := min_le_left _ _
  have hhi2 : hi ≤ T := min_le_right _ _
  have hlohi : lo < hi :=
    max_lt (lt_min (by linarith) (by linarith [ht.2])) (lt_min (by linarith [ht.1]) hT)
  set a := lo + (hi - lo) / 3
  set b := lo + 2 * (hi - lo) / 3
  have ha : 0 < a := by simp only [a]; linarith
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hab' : a < b := by simp only [a, b]; linarith
  have hb : b < T := by simp only [b]; linarith
  have good := P.ae_mu_eq Q ha hab hb
  have : (ae (volume.restrict (Ioc a b))).NeBot := ae_restrict_neBot.mpr (by
    rw [Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith)
  obtain ⟨s, hμs, hs⟩ := (good.and (ae_restrict_mem measurableSet_Ioc)).exists
  have hsI : s ∈ Icc 0 T := ⟨(ha.trans hs.1).le, (hs.2.trans_lt hb).le⟩
  refine hball ⟨?_, hsI⟩ (sol_m_eq_of_mu_eq P.h₁ P.h₂ hsI hμs x)
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  have h1 := hs.1
  have h2 := hs.2
  simp only [a, b] at h1 h2
  constructor <;> linarith

/-- `μ₁ = μ₂` on `[0, T]`. -/
theorem PairHyp.mu_eq (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀)
    (Q : MonoHyp F G T μ₁ μ₂ C₀) (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) : μ₁ t = μ₂ t := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [(P.h₁.2.2.2.2.1 t ht).2.1, (P.h₂.2.2.2.2.1 t ht).2.1]
  congr 1
  funext x
  rw [P.m_eq Q hT x ht]

/-- `u₁ = u₂` on `ℝᵈ × [0, T]`, by the maximum principle, once `μ₁ = μ₂`. -/
theorem PairHyp.u_eq (P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ B C₀) (hT : 0 < T)
    (hμ : ∀ t ∈ Icc 0 T, μ₁ t = μ₂ t) (x : Fin d → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u₁ x t = u₂ x t := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (P.hub₁ x 0 ⟨le_rfl, hT.le⟩)
  have key := eq_zero_of_backward_eq (w := fun x t => u₁ x t - u₂ x t)
    (b := fun x t i => (pderiv i (fun y => u₁ y t) x + pderiv i (fun y => u₂ y t) x) / 2)
    (M := 2 * B) hB (P.h₁.1.sub P.h₂.1) (fun x t ht => P.abs_w_le ht x)
    (fun t ht => (P.h₁.2.2.1 t ht).1.sub (P.h₂.2.2.1 t ht).1)
    (fun x t ht => (sol_hasDerivAt_u P.h₁ x ht).differentiableAt.sub
      (sol_hasDerivAt_u P.h₂ x ht).differentiableAt)
    (fun x t ht i => by
      have h1 := abs_le.mp (P.hgb₁ t ht i x)
      have h2 := abs_le.mp (P.hgb₂ t ht i x)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (fun t ht x => by
      have e1 := P.h₁.2.2.2.2.2.1 t ht x
      have e2 := P.h₂.2.2.2.2.2.1 t ht x
      rw [hμ t (Ioo_subset_Icc_self ht)] at e1
      have hd : deriv (fun s => u₁ x s - u₂ x s) t = deriv (u₁ x) t - deriv (u₂ x) t :=
        ((sol_hasDerivAt_u P.h₁ x ht).sub (sol_hasDerivAt_u P.h₂ x ht)).deriv
      have hg : ∀ i, grad (fun y => u₁ y t - u₂ y t) x i =
          grad (fun y => u₁ y t) x i - grad (fun y => u₂ y t) x i := fun i =>
        pderiv_sub' i (((P.h₁.2.2.1 t ht).1.differentiable (by norm_num)) x)
          (((P.h₂.2.2.1 t ht).1.differentiable (by norm_num)) x)
      have hs : ∑ i, (pderiv i (fun y => u₁ y t) x + pderiv i (fun y => u₂ y t) x) / 2 *
          (grad (fun y => u₁ y t) x i - grad (fun y => u₂ y t) x i) =
          (∑ i, grad (fun y => u₁ y t) x i ^ 2) / 2 - (∑ i, grad (fun y => u₂ y t) x i ^ 2) / 2 := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [grad]
        ring
      simp only [hd, divergence_grad_sub (P.h₁.2.2.1 t ht).1 (P.h₂.2.2.1 t ht).1, hg]
      rw [hs]
      linarith)
    (fun x => by
      rw [P.h₁.2.2.2.2.2.2.2.2 x, P.h₂.2.2.2.2.2.2.2.2 x, hμ T ⟨hT.le, le_rfl⟩, sub_self])
  have := key x t ht
  linarith

end

-- `hm₀` is a hypothesis of the source theorem (for existence); uniqueness does not use it.
set_option linter.unusedVariables false in
/-- **Lasry–Lions uniqueness, conditional on the named time-regularity hypothesis.** The
hypotheses of `MeanFieldGameSystemWanted.isMFGClassicalSolution_unique` verbatim, plus
`TimeDerivLocallyIntegrable T v` for `v = u₁, m₁, u₂, m₂` (local joint integrability of `∂ₜv` on
compact subsets of `ℝᵈ × (0, T)`), which is what the classical-solution definition, giving only
separate regularity in `x` and in `t`, does not provide. -/
theorem isMFGClassicalSolution_unique_of_timeDerivLocallyIntegrable
    (F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ) (m₀ : (Fin d → ℝ) → ℝ)
    {T : ℝ} (hT : 0 < T) (C₀ : ℝ)
    (hFb : ∀ x (μ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin d → ℝ)) → |F x μ| ≤ C₀)
    (hGb : ∀ x (μ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin d → ℝ)) → |G x μ| ≤ C₀)
    (hFL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) →
      |F x₁ μ₁ - F x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
    (hGL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) →
      |G x₁ μ₁ - G x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
    (hm₀ : (∀ x, 0 ≤ m₀ x) ∧ ∫ x, m₀ x = 1 ∧
      (∃ α ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ x y, |m₀ x - m₀ y| ≤ C * ‖x - y‖ ^ α) ∧
      Integrable (fun x => ‖x‖ ^ 2 * m₀ x))
    (hFmono : ∀ μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) → μ₁ ≠ μ₂ →
      0 < (∫ x, (F x μ₁ - F x μ₂) ∂(μ₁ : Measure (Fin d → ℝ))) -
        ∫ x, (F x μ₁ - F x μ₂) ∂(μ₂ : Measure (Fin d → ℝ)))
    (hGmono : ∀ μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) →
      0 ≤ (∫ x, (G x μ₁ - G x μ₂) ∂(μ₁ : Measure (Fin d → ℝ))) -
        ∫ x, (G x μ₁ - G x μ₂) ∂(μ₂ : Measure (Fin d → ℝ)))
    {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ} {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂)
    (hbd₁ : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u₁ x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₁ y t) x‖ ≤ B)
    (hbd₂ : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u₂ x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₂ y t) x‖ ≤ B)
    (hu₁ : TimeDerivLocallyIntegrable T u₁) (hu₂ : TimeDerivLocallyIntegrable T u₂)
    (hm₁ : TimeDerivLocallyIntegrable T m₁) (hm₂ : TimeDerivLocallyIntegrable T m₂) :
    ∀ x, ∀ t ∈ Icc 0 T, u₁ x t = u₂ x t ∧ m₁ x t = m₂ x t := by
  obtain ⟨B₁, hB₁⟩ := hbd₁
  obtain ⟨B₂, hB₂⟩ := hbd₂
  have mom₁ : ∀ t ∈ Icc 0 T, Integrable (fun y => ‖y‖) (μ₁ t : Measure (Fin d → ℝ)) :=
    fun t ht => (h₁.2.2.2.2.1 t ht).2.2
  have mom₂ : ∀ t ∈ Icc 0 T, Integrable (fun y => ‖y‖) (μ₂ t : Measure (Fin d → ℝ)) :=
    fun t ht => (h₂.2.2.2.2.1 t ht).2.2
  -- Lipschitz in `x`, hence continuous
  have lipF : ∀ μ : ProbabilityMeasure (Fin d → ℝ),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin d → ℝ)) → Continuous fun y => F y μ :=
    fun μ hμ => (LipschitzWith.of_dist_le' (K := C₀) fun x y => by
      have := hFL x y μ μ hμ hμ
      rw [wasserstein_self one_pos, ENNReal.toReal_zero, add_zero] at this
      rwa [Real.dist_eq, dist_eq_norm]).continuous
  have lipG : ∀ μ : ProbabilityMeasure (Fin d → ℝ),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin d → ℝ)) → Continuous fun y => G y μ :=
    fun μ hμ => (LipschitzWith.of_dist_le' (K := C₀) fun x y => by
      have := hGL x y μ μ hμ hμ
      rw [wasserstein_self one_pos, ENNReal.toReal_zero, add_zero] at this
      rwa [Real.dist_eq, dist_eq_norm]).continuous
  have hT' : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have P : PairHyp F G m₀ T u₁ m₁ u₂ m₂ μ₁ μ₂ (max B₁ B₂) C₀ :=
    { h₁ := h₁, h₂ := h₂, hu₁ := hu₁, hu₂ := hu₂, hm₁ := hm₁, hm₂ := hm₂
      hub₁ := fun x t ht => ((hB₁ x).1 t ht).trans (le_max_left _ _)
      hub₂ := fun x t ht => ((hB₂ x).1 t ht).trans (le_max_right _ _)
      hgb₁ := fun t ht i x => by
        have := norm_le_pi_norm (grad (fun y => u₁ y t) x) i
        rw [Real.norm_eq_abs] at this
        exact this.trans (((hB₁ x).2 t ht).trans (le_max_left _ _))
      hgb₂ := fun t ht i x => by
        have := norm_le_pi_norm (grad (fun y => u₂ y t) x) i
        rw [Real.norm_eq_abs] at this
        exact this.trans (((hB₂ x).2 t ht).trans (le_max_right _ _))
      hF₁ := fun s hs => lipF _ (mom₁ s (Ioo_subset_Icc_self hs))
      hF₂ := fun s hs => lipF _ (mom₂ s (Ioo_subset_Icc_self hs))
      hFb₁ := fun s hs x => hFb x _ (mom₁ s (Ioo_subset_Icc_self hs))
      hFb₂ := fun s hs x => hFb x _ (mom₂ s (Ioo_subset_Icc_self hs)) }
  have Q : MonoHyp F G T μ₁ μ₂ C₀ :=
    { hFpos := fun s hs hne => hFmono _ _ (mom₁ s (Ioo_subset_Icc_self hs))
        (mom₂ s (Ioo_subset_Icc_self hs)) hne
      hG₁ := lipG _ (mom₁ T hT')
      hG₂ := lipG _ (mom₂ T hT')
      hGb₁ := fun x => hGb x _ (mom₁ T hT')
      hGb₂ := fun x => hGb x _ (mom₂ T hT')
      hGnn := hGmono _ _ (mom₁ T hT') (mom₂ T hT') }
  intro x t ht
  exact ⟨P.u_eq hT (fun s hs => P.mu_eq Q hT hs) x ht, P.m_eq Q hT x ht⟩

end MathlibExt.GameTheory.MFGUniqueness
