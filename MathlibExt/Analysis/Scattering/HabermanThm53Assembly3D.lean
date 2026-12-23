/-
Copyright (c) 2026 atlas-lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import MathlibExt.Analysis.Scattering.HabermanLemma51Average3D
public import MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

/-!
# Haberman Theorem 5.3 → `HabermanGoodFrames`: the assembly (AH81, P3)

Haberman (arXiv:1410.2201), Theorem 5.3 and the selection before (30), in the target form
`HabermanGoodFrames a₁ a₂` of AH93 (`HabermanW13Calderon3D.lean`).

The averaging measure is the single probability measure `rotRho` on rotations
(`HabermanRotationAverage3D.lean`, Haberman's (20) is `lintegral_rot_apply`), and the `τ`-average is
over `[M, 2M]`, as in `habXdotAvg_eq_rot`.

## What is proved here (no hypotheses beyond those displayed)

* `habermanGoodFrames_of_avgSmall`: the **selection step**. If for every frame `F` and `ε > 0` the
  `τ`-averaged `ρ`-measure of the rotations at which `HabSmallAt` fails gets arbitrarily small for
  arbitrarily large `M` (`HabAvgSmall`), then `HabermanGoodFrames a₁ a₂`. The point is that the
  rotations within `η` of the identity have positive `ρ`-mass (`rotRho_near_one_pos`).
* `habPotSmall_of_ratio_le`, `habMulSmall_of_ratio_le`, `habSmallAt_of_ratioSum_le`: smallness from
  the sup-ratios `habPotRatio` / `habMulRatio` (the squared `X^{-1/2}` norm and the squared
  multiplier norm, as `ℝ≥0∞` suprema).
* `frequently_lt_of_tsum_inv_ne_top`: `∑ (k+1)⁻¹ aₖ < ∞ ⇒ aₖ < η` for infinitely many `k`
  (Haberman's "since `∑ 1/k = ∞`").
* `habAvgSmall_of_thm53`: **Theorem 5.3 in averaged form ⇒ `HabAvgSmall`**, by Markov and the
  dyadic selection. The hypothesis `HabThm53` is Haberman's (21)–(23) for the ratio sum:
  `ratioSum(τ, UF) ≤ P(τ,U) + C_k + A_k(U)` on `τ ∈ [2^k, 2^{k+1}]`, with the `τ,U`-average of `P`
  tending to `0` (21), `C_k → 0` (the constant part of (22)) and `∑ (k+1)⁻¹ ∫ A_k^p dρ < ∞` (23).
* `habermanGoodFrames_of_thm53`: the composite; `habThm53_zero` shows the hypothesis is not
  vacuous.

## What is still missing for `HabThm53` (named, not proved)

1. **(21)** for `a = ½∇log γ`: Lemma 5.2 (`habermanLemma52`, done) gives the bound on the high
   part; the low/compact-support split needs **mollification** of `a` in `L³` and the Lemma 5.2
   constant `27648/(πM)` summed over the mollified pieces. Not formalized.
2. **(22)** from **Lemma 4.2** (the bilinear estimate, Lemma 4.2 thread, branch
   `claude/project-thread-x04eyw`, `HabermanLemma42LowLow3D.lean`): for `0 ≤ β < 17/24`, a
   bound `S` on `(λ/τ)^β · max(1, (λ/ν)^{1/3}) · ‖habT τ F k m j a_j‖₃` for all `(k, m, j)` gives
   `‖∫ habLL τ F G a u v‖ ≤ C β · S · X_F(u)^{1/2} X_G(v)^{1/2}`. With `F := U F₀`, `C β² · S²`
   (for the smallest `S`) is the multiplier ratio, i.e. `C_M + A_M(U)` after splitting `a`.
3. **(23)** from **Lemma 5.1** (`habLemma51_of_endpoints`, `lintegral_rot_dir_sq_le`, done here in
   fibred form) plus the **Littlewood–Paley square function** in `L³` on `ℝ³` (absent from
   Mathlib) to sum the dyadic pieces, and the **`L²` convolution theorem** `𝓕(K ∗ f) = 𝓕K · 𝓕f`
   for `f ∈ L²` (Mathlib has Plancherel on `Lp` but not this) to turn
   `lintegral_rot_dir_sq_le` into the averaged `L²` endpoint `h2`.
4. The concrete kernels `P_λ P^{Ue₁}_{≤ν}` with their `L¹` bounds (the `L^∞` endpoint `hinf`).
5. Measurability of `U ↦ ratioSum` and of `P τ`, `A k` (stated as hypotheses in `HabThm53`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal SchwartzMap
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The selection step -/

/-- Rotations `U` at which `HabSmallAt τ (U F)` fails. -/
def habBadSet (τ : ℝ) (F : HabFrame) (a₁ a₂ : R3 → R3) (ε : ℝ) : Set Rot :=
  {U | ¬ HabSmallAt τ (F.map (rotU U)) a₁ a₂ ε}

/-- Rotations within `η` of the identity. -/
def rotNear (η : ℝ) : Set Rot := {U | ∀ x, ‖rotU U x - x‖ ≤ η * ‖x‖}

/-- **Averaged smallness** (the conclusion of Theorem 5.3 that the selection uses): the
`τ ∈ [M, 2M]`-average of the `ρ`-measure of the bad rotations is `≤ δ` for some `M ≥ M₀`. -/
def HabAvgSmall (a₁ a₂ : R3 → R3) : Prop :=
  ∀ (F : HabFrame) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∀ M₀ : ℝ, ∃ M, M₀ ≤ M ∧ 0 < M ∧
    (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), rotRho (habBadSet τ F a₁ a₂ ε) ≤ δ

theorem volume_Icc_two_mul (M : ℝ) :
    (volume (Icc M (2 * M)) : ℝ≥0∞) = ENNReal.ofReal M := by
  rw [Real.volume_Icc]; congr 1; ring

/-- **The selection step before Haberman's (30).** -/
theorem habermanGoodFrames_of_avgSmall {a₁ a₂ : R3 → R3} (h : HabAvgSmall a₁ a₂) :
    HabermanGoodFrames a₁ a₂ := by
  refine ⟨fun F ε η M₀ hε hη => ?_⟩
  have hS : 0 < rotRho (rotNear η) := rotRho_near_one_pos hη
  have hSt : rotRho (rotNear η) ≠ ⊤ := measure_ne_top _ _
  obtain ⟨M, hM0, hMpos, hbad⟩ :=
    h F ε hε (rotRho (rotNear η) / 2) (ENNReal.half_pos hS.ne') M₀
  by_contra hno
  push Not at hno
  have hsub : ∀ τ ∈ Icc M (2 * M), rotRho (rotNear η) ≤ rotRho (habBadSet τ F a₁ a₂ ε) :=
    fun τ hτ => measure_mono fun U hU => hno τ (hM0.trans hτ.1) (rotU U) hU
  have hint : rotRho (rotNear η) * ENNReal.ofReal M ≤
      ∫⁻ τ in Icc M (2 * M), rotRho (habBadSet τ F a₁ a₂ ε) := by
    calc rotRho (rotNear η) * ENNReal.ofReal M
        = ∫⁻ _ in Icc M (2 * M), rotRho (rotNear η) := by
          rw [setLIntegral_const, volume_Icc_two_mul M]
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc hsub
  have hM' : ENNReal.ofReal M ≠ 0 := by simpa using hMpos
  have : rotRho (rotNear η) ≤ rotRho (rotNear η) / 2 := by
    calc rotRho (rotNear η)
        = (ENNReal.ofReal M)⁻¹ * (rotRho (rotNear η) * ENNReal.ofReal M) := by
          rw [mul_comm (rotRho _), ← mul_assoc, ENNReal.inv_mul_cancel hM' ENNReal.ofReal_ne_top,
            one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hint
      _ ≤ _ := hbad
  exact absurd this (not_le.2 (ENNReal.half_lt_self hS.ne' hSt))

/-! ## Smallness from sup-ratios -/

/-- Close `x ≤ s` when `x` is one of the summands of `s` (in `ℝ≥0∞`). -/
syntax "hab_le_sum" : tactic
macro_rules
  | `(tactic| hab_le_sum) => `(tactic| first
      | exact le_rfl
      | (refine le_trans ?_ le_self_add; hab_le_sum)
      | (refine le_trans ?_ le_add_self; hab_le_sum))

/-- The squared `X^{-1/2}_{τ,G}` norm of `q_a`, as a supremum of ratios. -/
def habPotRatio (τ : ℝ) (G : HabFrame) (a : R3 → R3) : ℝ≥0∞ :=
  ⨆ u : 𝓢(R3, ℂ), ‖habPotForm a u‖ₑ ^ 2 / habX τ G (1 / 2) u

/-- The squared multiplier norm of `q_a` from `X^{1/2}_{ζ}` × `X^{1/2}_{-ζ}`. -/
def habMulRatio (τ : ℝ) (G : HabFrame) (a : R3 → R3) : ℝ≥0∞ :=
  ⨆ (u : 𝓢(R3, ℂ)) (v : 𝓢(R3, ℂ)),
    ‖habPotForm a (fun x => u x * v x)‖ₑ ^ 2 / (habX τ G (1 / 2) u * habX τ G.neg (1 / 2) v)

theorem habPotSmall_of_ratio_le {τ : ℝ} {G : HabFrame} {a : R3 → R3} {ε : ℝ≥0∞} (hε0 : ε ≠ 0)
    (hεt : ε ≠ ⊤) (h : habPotRatio τ G a ≤ ε) : HabPotSmall τ G a ε := by
  intro u
  have hu : ‖habPotForm a u‖ₑ ^ 2 / habX τ G (1 / 2) u ≤ ε :=
    (le_iSup (fun u : 𝓢(R3, ℂ) => ‖habPotForm a u‖ₑ ^ 2 / habX τ G (1 / 2) u) u).trans h
  exact (ENNReal.div_le_iff_le_mul (Or.inr hεt) (Or.inr hε0)).1 hu

theorem habMulSmall_of_ratio_le {τ : ℝ} {G : HabFrame} {a : R3 → R3} {ε : ℝ≥0∞} (hε0 : ε ≠ 0)
    (hεt : ε ≠ ⊤) (h : habMulRatio τ G a ≤ ε) : HabMulSmall τ G a ε := by
  intro u v
  have huv : ‖habPotForm a (fun x => u x * v x)‖ₑ ^ 2 /
      (habX τ G (1 / 2) u * habX τ G.neg (1 / 2) v) ≤ ε :=
    ((le_iSup₂ (f := fun (u v : 𝓢(R3, ℂ)) => ‖habPotForm a (fun x => u x * v x)‖ₑ ^ 2 /
      (habX τ G (1 / 2) u * habX τ G.neg (1 / 2) v)) u v)).trans h
  rw [ENNReal.div_le_iff_le_mul (Or.inr hεt) (Or.inr hε0)] at huv
  rwa [← mul_assoc] at huv

/-- The sum of the eight ratios that `HabSmallAt` controls. -/
def habRatioSum (τ : ℝ) (F : HabFrame) (a₁ a₂ : R3 → R3) : ℝ≥0∞ :=
  habPotRatio τ F a₁ + habMulRatio τ F a₁ + habPotRatio τ F.neg a₁ + habMulRatio τ F.neg a₁ +
    (habPotRatio τ F a₂ + habMulRatio τ F a₂ + habPotRatio τ F.neg a₂ + habMulRatio τ F.neg a₂)

theorem habSmallAt_of_ratioSum_le {τ : ℝ} {F : HabFrame} {a₁ a₂ : R3 → R3} {ε : ℝ} (hε : 0 < ε)
    (h : habRatioSum τ F a₁ a₂ ≤ ENNReal.ofReal (ε ^ 2)) : HabSmallAt τ F a₁ a₂ ε := by
  have h0 : ENNReal.ofReal (ε ^ 2) ≠ 0 := by simp [hε.ne']
  have ht : ENNReal.ofReal (ε ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold habRatioSum at h
  intro a ha G hG
  rcases ha with rfl | rfl <;> rcases hG with rfl | rfl <;>
    refine ⟨habPotSmall_of_ratio_le h0 ht (le_trans ?_ h),
      habMulSmall_of_ratio_le h0 ht (le_trans ?_ h)⟩ <;> hab_le_sum

theorem habBadSet_subset {τ : ℝ} {F : HabFrame} {a₁ a₂ : R3 → R3} {ε : ℝ} (hε : 0 < ε) :
    habBadSet τ F a₁ a₂ ε ⊆
      {U | ENNReal.ofReal (ε ^ 2) ≤ habRatioSum τ (F.map (rotU U)) a₁ a₂} := fun U hU => by
  by_contra hle
  exact hU (habSmallAt_of_ratioSum_le hε (not_le.1 hle).le)

/-! ## `∑ 1/k = ∞` -/

theorem tsum_inv_nat_succ_eq_top : ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ = ⊤ := by
  have e : ∀ k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ = (((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) := by
    intro k
    rw [ENNReal.coe_inv (by positivity)]
    push_cast; rfl
  simp_rw [e]
  rw [ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
  intro hs
  apply Real.not_summable_natCast_inv
  refine (summable_nat_add_iff 1).1 ?_
  simpa using hs

theorem frequently_lt_of_tsum_inv_ne_top_of_ne_top {a : ℕ → ℝ≥0∞}
    (h : ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * a k ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) (hηt : η ≠ ⊤) :
    ∃ᶠ k in atTop, a k < η := by
  rw [Filter.frequently_atTop]
  intro K
  by_contra hno
  push Not at hno
  have hpt : ∀ k : ℕ, η * ((k : ℝ≥0∞) + 1)⁻¹ ≤
      ((k : ℝ≥0∞) + 1)⁻¹ * a k + (if k < K then η * ((k : ℝ≥0∞) + 1)⁻¹ else 0) := by
    intro k
    by_cases hk : k < K
    · simp [hk]
    · simp only [hk, ite_false, add_zero]
      rw [mul_comm]; exact mul_le_mul' le_rfl (hno k (not_lt.1 hk))
  have hsum := tsum_le_tsum hpt
  rw [ENNReal.tsum_mul_left, tsum_inv_nat_succ_eq_top, ENNReal.mul_top hη.ne',
    tsum_add] at hsum
  have hfin : ∑' k : ℕ, (if k < K then η * ((k : ℝ≥0∞) + 1)⁻¹ else 0) ≠ ⊤ := by
    rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by simp_all)]
    refine ENNReal.sum_ne_top.2 fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simp only [hk, ite_true]
    exact ENNReal.mul_ne_top hηt (ENNReal.inv_ne_top.2 (by simp))
  exact ENNReal.add_ne_top.2 ⟨h, hfin⟩ (top_le_iff.1 hsum)

/-- `∑ (k+1)⁻¹ aₖ < ∞` forces `aₖ < η` infinitely often (Haberman: "since `∑ 1/k = ∞`"). -/
theorem frequently_lt_of_tsum_inv_ne_top {a : ℕ → ℝ≥0∞}
    (h : ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * a k ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ᶠ k in atTop, a k < η :=
  (frequently_lt_of_tsum_inv_ne_top_of_ne_top h (lt_min hη one_pos) (by simp)).mono
    fun _ hk => hk.trans_le (min_le_left _ _)

/-! ## Theorem 5.3 (averaged form) ⇒ averaged smallness -/

/-- **Haberman's Theorem 5.3, (21)–(23), for the ratio sum**, on dyadic blocks `τ ∈ [2^k, 2^{k+1}]`:
for every frame `F` there are a potential part `P` (whose `τ, U`-average tends to `0`: (21)), a
constant part `C_k → 0` and a rotation-dependent part `A_k(U)` (Haberman's `C_M + A_M(U)` in (22))
with `∑ (k+1)⁻¹ ∫ A_k^p dρ < ∞` ((23); Haberman's `k⁻¹` shifted to avoid `k = 0`). -/
def HabThm53 (a₁ a₂ : R3 → R3) : Prop :=
  ∀ F : HabFrame, ∃ (P : ℝ → Rot → ℝ≥0∞) (C : ℕ → ℝ≥0∞) (A : ℕ → Rot → ℝ≥0∞) (p : ℝ), 0 < p ∧
    (∀ τ, Measurable (P τ)) ∧ (∀ k, Measurable (A k)) ∧
    (∀ (k : ℕ) (τ : ℝ), τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k) → ∀ U,
      habRatioSum τ (F.map (rotU U)) a₁ a₂ ≤ P τ U + C k + A k U) ∧
    Tendsto (fun k : ℕ => (ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, P τ U ∂rotRho) atTop (𝓝 0) ∧
    Tendsto C atTop (𝓝 0) ∧
    ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ∫⁻ U, A k U ^ p ∂rotRho ≠ ⊤

theorem habAvgSmall_of_thm53 {a₁ a₂ : R3 → R3} (h : HabThm53 a₁ a₂) : HabAvgSmall a₁ a₂ := by
  intro F ε hε δ hδ M₀
  obtain ⟨P, C, A, p, hp, hPm, hAm, hsplit, hP, hC, hA⟩ := h F
  set c : ℝ≥0∞ := ENNReal.ofReal (ε ^ 2)
  have hc0 : c ≠ 0 := by simp [c, hε.ne']
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set c3 : ℝ≥0∞ := c / 3
  have hc30 : c3 ≠ 0 := by simp [c3, hc0]
  have hc3t : c3 ≠ ⊤ := ENNReal.div_ne_top hct (by norm_num)
  have hc3p0 : c3 ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc30) hc3t).ne'
  have hc3pt : c3 ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hc3t
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ.ne').ne'
  have e1 : ∀ᶠ k : ℕ in atTop, (ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, P τ U ∂rotRho < δ / 2 * c3 :=
    (tendsto_order.1 hP).2 _ (pos_iff_ne_zero.2 (mul_ne_zero hδ2 hc30))
  have e2 : ∀ᶠ k : ℕ in atTop, C k < c3 := (tendsto_order.1 hC).2 _ (pos_iff_ne_zero.2 hc30)
  have e3 : ∀ᶠ k : ℕ in atTop, M₀ ≤ (2 : ℝ) ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop M₀
  have f4 : ∃ᶠ k : ℕ in atTop, ∫⁻ U, A k U ^ p ∂rotRho < δ / 2 * c3 ^ p :=
    frequently_lt_of_tsum_inv_ne_top hA (pos_iff_ne_zero.2 (mul_ne_zero hδ2 hc3p0))
  obtain ⟨k, hk4, hk1, hk2, hk3⟩ := (f4.and_eventually (e1.and (e2.and e3))).exists
  set M : ℝ := 2 ^ k
  have hMpos : 0 < M := by positivity
  refine ⟨M, hk3, hMpos, ?_⟩
  -- pointwise in `τ`: Markov on `P τ` and on `A k ^ p`
  have hpt : ∀ τ ∈ Icc M (2 * M), rotRho (habBadSet τ F a₁ a₂ ε) ≤
      (∫⁻ U, P τ U ∂rotRho) / c3 + (∫⁻ U, A k U ^ p ∂rotRho) / c3 ^ p := by
    intro τ hτ
    have hsub : habBadSet τ F a₁ a₂ ε ⊆ {U | c3 ≤ P τ U} ∪ {U | c3 ^ p ≤ A k U ^ p} := by
      intro U hU
      by_contra hno
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno
      have hA' : A k U < c3 := by
        by_contra hle
        exact (not_le.2 hno.2) (ENNReal.rpow_le_rpow (not_lt.1 hle) hp.le)
      have hlt : habRatioSum τ (F.map (rotU U)) a₁ a₂ < c := by
        calc _ ≤ P τ U + C k + A k U := hsplit k τ hτ U
          _ < c3 + c3 + c3 := ENNReal.add_lt_add (ENNReal.add_lt_add hno.1 hk2) hA'
          _ = c := ENNReal.add_thirds c
      exact (not_le.2 hlt) (habBadSet_subset hε hU)
    calc rotRho (habBadSet τ F a₁ a₂ ε)
        ≤ rotRho ({U | c3 ≤ P τ U} ∪ {U | c3 ^ p ≤ A k U ^ p}) := measure_mono hsub
      _ ≤ rotRho {U | c3 ≤ P τ U} + rotRho {U | c3 ^ p ≤ A k U ^ p} := measure_union_le _ _
      _ ≤ _ := add_le_add (meas_ge_le_lintegral_div (hPm τ).aemeasurable hc30 hc3t)
          (meas_ge_le_lintegral_div ((hAm k).pow_const p).aemeasurable hc3p0 hc3pt)
  have hM' : ENNReal.ofReal M ≠ 0 := by simpa using hMpos
  calc (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), rotRho (habBadSet τ F a₁ a₂ ε)
      ≤ (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M),
          ((∫⁻ U, P τ U ∂rotRho) / c3 + (∫⁻ U, A k U ^ p ∂rotRho) / c3 ^ p) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc hpt)
    _ = (ENNReal.ofReal M)⁻¹ * (∫⁻ τ in Icc M (2 * M), ∫⁻ U, P τ U ∂rotRho) / c3 +
          (∫⁻ U, A k U ^ p ∂rotRho) / c3 ^ p := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, volume_Icc_two_mul M]
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc30), mul_add, ← mul_assoc]
        congr 1
        rw [mul_comm _ (ENNReal.ofReal M), ← mul_assoc,
          ENNReal.inv_mul_cancel hM' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ δ / 2 + δ / 2 := add_le_add (ENNReal.div_le_of_le_mul hk1.le)
        (ENNReal.div_le_of_le_mul hk4.le)
    _ = δ := ENNReal.add_halves δ

/-- **Theorem 5.3 (averaged form) ⇒ `HabermanGoodFrames`.** -/
theorem habermanGoodFrames_of_thm53 {a₁ a₂ : R3 → R3} (h : HabThm53 a₁ a₂) :
    HabermanGoodFrames a₁ a₂ :=
  habermanGoodFrames_of_avgSmall (habAvgSmall_of_thm53 h)

/-- Non-vacuity: `HabThm53 0 0` holds (all parts `0`). -/
theorem habThm53_zero : HabThm53 0 0 := by
  intro F
  have hz : ∀ τ G, habRatioSum τ G (0 : R3 → R3) 0 = 0 := by
    intro τ G
    simp [habRatioSum, habPotRatio, habMulRatio, habPotForm_zero]
  refine ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0, 1, one_pos, fun _ => measurable_const,
    fun _ => measurable_const, fun k τ _ U => by simp [hz], by simp, tendsto_const_nhds, ?_⟩
  simp

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
