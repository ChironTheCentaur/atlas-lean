/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Dynamics.Ergodic.Function
import MathlibExt.Dynamics.Ergodic.KingmanSigned

/-!
# The Furstenberg–Kesten Theorem: Almost-Sure Growth Rate of Random Matrix Products

Proves the **Furstenberg–Kesten theorem** (Furstenberg & Kesten 1960; Karlsson §1.5; Cohen 1982,
Theorem 4.1(v)): for any measure-preserving transformation `T` on a probability space `(Ω, μ)` and
any measurable random `d × d` real matrix `X : Ω → Matrix (Fin d) (Fin d) ℝ` satisfying
`∫ log⁺ ‖X ω‖ dμ < ∞`, the normalized logarithmic norms
`n⁻¹ * log ‖X(T^{n-1} ω) ⋯ X(T ω) X(ω)‖` converge almost surely in `EReal` (allowing `-∞` for
singular products) to a limit `γ(ω) < ∞`, which is almost surely constant whenever `T` is ergodic.

## Proof method

Rather than assuming `log ‖X‖ ∈ L¹` (which fails for singular matrices), for each integer `M : ℕ`
we define the **shifted lower-truncated cocycle** directly from `ENNReal.log` in `EReal`:
`shiftedTrunc T X M n ω := (max (logNormProduct T X n ω + M * n) 0).toReal`.
Each `shiftedTrunc T X M` is a nonnegative, measurable, integrable (dominated by the Birkhoff sum
of `posLog ‖X ·‖` plus `M * n`), subadditive cocycle over `T`. Applying
`StatMech.KingmanSigned.exists_invariant_limit_of_nonneg` yields for every `M : ℕ` an integrable,
`T`-invariant limit `h M : Ω → ℝ` such that `shiftedTrunc T X M n ω / n → h M ω` a.e. Setting
`g M ω := h M ω - M` and `γ ω := ⨅ M : ℕ, (g M ω : EReal)` passes `M → ∞` deterministically in
`EReal` (handling both finite limits and `-∞`), and ergodic constancy follows immediately from
`Ergodic.ae_eq_const_of_ae_eq_comp_ae` applied to each `h M`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Dynamics.Ergodic.FurstenbergKesten

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

variable {d : ℕ} {Ω : Type*}

/-- The product `X(T^{n-1} ω) ⋯ X(T ω) X(ω)` of the matrices along the orbit of `ω`
(the identity for `n = 0`). -/
def orbitProduct (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Ω → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | n + 1, ω => X (T^[n] ω) * orbitProduct T X n ω

/-- `log ‖X_{n-1} ⋯ X_0‖` in `EReal` (equal to `-∞` when the product is zero), for the `ℓ∞`
operator norm. -/
noncomputable def logNormProduct (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (ω : Ω) : EReal :=
  ENNReal.log (‖orbitProduct T X n ω‖₊ : ℝ≥0∞)

/-! ### Section 1: Cocycle factorization, subadditivity, and Birkhoff upper bound -/

theorem orbitProduct_add (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (m n : ℕ) (ω : Ω) :
    orbitProduct T X (m + n) ω =
      orbitProduct T X n (T^[m] ω) * orbitProduct T X m ω := by
  induction n with
  | zero => simp [orbitProduct]
  | succ n ih =>
    rw [Nat.add_succ, orbitProduct, orbitProduct, ih, ← Matrix.mul_assoc]
    congr 2
    rw [add_comm m n, Function.iterate_add_apply]

theorem logNormProduct_add_le (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (m n : ℕ) (ω : Ω) :
    logNormProduct T X (m + n) ω ≤
      logNormProduct T X m ω + logNormProduct T X n (T^[m] ω) := by
  unfold logNormProduct
  rw [orbitProduct_add]
  have hmul : ‖orbitProduct T X n (T^[m] ω) * orbitProduct T X m ω‖₊ ≤
      ‖orbitProduct T X m ω‖₊ * ‖orbitProduct T X n (T^[m] ω)‖₊ := by
    rw [mul_comm]
    exact Matrix.linfty_opNNNorm_mul _ _
  have hcoe : (‖orbitProduct T X n (T^[m] ω) * orbitProduct T X m ω‖₊ : ℝ≥0∞) ≤
      (‖orbitProduct T X m ω‖₊ : ℝ≥0∞) * (‖orbitProduct T X n (T^[m] ω)‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.mpr hmul
  calc ENNReal.log (‖orbitProduct T X n (T^[m] ω) * orbitProduct T X m ω‖₊ : ℝ≥0∞)
      ≤ ENNReal.log ((‖orbitProduct T X m ω‖₊ : ℝ≥0∞) *
          (‖orbitProduct T X n (T^[m] ω)‖₊ : ℝ≥0∞)) := ENNReal.log_monotone hcoe
    _ = ENNReal.log (‖orbitProduct T X m ω‖₊ : ℝ≥0∞) +
          ENNReal.log (‖orbitProduct T X n (T^[m] ω)‖₊ : ℝ≥0∞) := ENNReal.log_mul_add

private lemma ennreal_log_nnNorm_le_posLog (A : Matrix (Fin d) (Fin d) ℝ) :
    ENNReal.log (‖A‖₊ : ℝ≥0∞) ≤ ((Real.posLog ‖A‖ : ℝ) : EReal) := by
  by_cases h0 : ‖A‖₊ = 0
  · rw [h0, ENNReal.coe_zero, ENNReal.log_zero]
    exact bot_le
  · rw [ENNReal.log_of_nnreal h0, EReal.coe_le_coe_iff, Real.posLog_apply]
    exact le_max_right _ _

private lemma nnNorm_one_le (d : ℕ) :
    ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖₊ ≤ 1 := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ : Fin d => (1 : ℝ)) :=
    (Matrix.diagonal_one).symm
  rw [h1, Matrix.linfty_opNNNorm_diagonal, Pi.nnNorm_def]
  exact Finset.sup_le fun _ _ => by simp

private lemma logNormProduct_le_birkhoffSum_posLog (T : Ω → Ω)
    (X : Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (ω : Ω) :
    logNormProduct T X n ω ≤
      ((birkhoffSum T (fun y => Real.posLog ‖X y‖) n ω : ℝ) : EReal) := by
  induction n with
  | zero =>
    unfold logNormProduct
    simp only [orbitProduct, birkhoffSum_zero]
    calc ENNReal.log (‖(1 : Matrix (Fin d) (Fin d) ℝ)‖₊ : ℝ≥0∞)
        ≤ ENNReal.log (1 : ℝ≥0∞) :=
          ENNReal.log_monotone (by exact_mod_cast nnNorm_one_le d)
      _ = 0 := ENNReal.log_one
  | succ n ih =>
    have h1 : orbitProduct T X 1 (T^[n] ω) = X (T^[n] ω) := by
      simp [orbitProduct]
    calc logNormProduct T X (n + 1) ω
        ≤ logNormProduct T X n ω + logNormProduct T X 1 (T^[n] ω) :=
          logNormProduct_add_le T X n 1 ω
      _ ≤ ((birkhoffSum T (fun y => Real.posLog ‖X y‖) n ω : ℝ) : EReal) +
            ((Real.posLog ‖X (T^[n] ω)‖ : ℝ) : EReal) := by
          refine add_le_add ih ?_
          unfold logNormProduct
          rw [h1]
          exact ennreal_log_nnNorm_le_posLog (X (T^[n] ω))
      _ = ((birkhoffSum T (fun y => Real.posLog ‖X y‖) (n + 1) ω : ℝ) : EReal) := by
          rw [← EReal.coe_add, birkhoffSum_succ_apply]

/-! ### Section 2: Shifted lower-truncated nonnegative subadditive cocycle -/

/-- Shifted lower-truncated cocycle `max (log ‖orbitProduct T X n ω‖ + M * n, 0) ∈ ℝ≥0`.
Defined directly from `ENNReal.log` in `EReal` so singular (`0`) products map cleanly to `0`. -/
noncomputable def shiftedTrunc (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M n : ℕ) (ω : Ω) : ℝ :=
  (max (logNormProduct T X n ω + (((M : ℝ) * (n : ℝ) : ℝ) : EReal)) 0).toReal

private lemma coe_shiftedTrunc (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M n : ℕ) (ω : Ω) :
    ((shiftedTrunc T X M n ω : ℝ) : EReal) =
      max (logNormProduct T X n ω + (((M : ℝ) * (n : ℝ) : ℝ) : EReal)) 0 := by
  unfold shiftedTrunc
  apply EReal.coe_toReal
  · refine (max_lt ?_ (EReal.coe_lt_top 0)).ne
    exact EReal.add_lt_top (ENNReal.log_lt_top_iff.mpr ENNReal.coe_lt_top).ne (EReal.coe_ne_top _)
  · exact (lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_max_right _ _)).ne'

private lemma shiftedTrunc_nonneg (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M n : ℕ) (ω : Ω) : 0 ≤ shiftedTrunc T X M n ω :=
  EReal.toReal_nonneg (le_max_right _ _)

private lemma shiftedTrunc_subadditive (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M m n : ℕ) (ω : Ω) :
    shiftedTrunc T X M (m + n) ω ≤
      shiftedTrunc T X M m ω + shiftedTrunc T X M n (T^[m] ω) := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, coe_shiftedTrunc, coe_shiftedTrunc, coe_shiftedTrunc]
  refine max_le ?_ ?_
  · have hMn : (((M : ℝ) * ((m + n : ℕ) : ℝ) : ℝ) : EReal) =
        (((M : ℝ) * (m : ℝ) : ℝ) : EReal) + (((M : ℝ) * (n : ℝ) : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      push_cast
      ring
    calc logNormProduct T X (m + n) ω + (((M : ℝ) * ((m + n : ℕ) : ℝ) : ℝ) : EReal)
        ≤ (logNormProduct T X m ω + logNormProduct T X n (T^[m] ω)) +
            ((((M : ℝ) * (m : ℝ) : ℝ) : EReal) + (((M : ℝ) * (n : ℝ) : ℝ) : EReal)) := by
          rw [hMn]
          exact add_le_add (logNormProduct_add_le T X m n ω) le_rfl
      _ = (logNormProduct T X m ω + (((M : ℝ) * (m : ℝ) : ℝ) : EReal)) +
            (logNormProduct T X n (T^[m] ω) + (((M : ℝ) * (n : ℝ) : ℝ) : EReal)) :=
          add_add_add_comm _ _ _ _
      _ ≤ max (logNormProduct T X m ω + (((M : ℝ) * (m : ℝ) : ℝ) : EReal)) 0 +
            max (logNormProduct T X n (T^[m] ω) + (((M : ℝ) * (n : ℝ) : ℝ) : EReal)) 0 :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc (0 : EReal) = 0 + 0 := (add_zero 0).symm
      _ ≤ max (logNormProduct T X m ω + (((M : ℝ) * (m : ℝ) : ℝ) : EReal)) 0 +
            max (logNormProduct T X n (T^[m] ω) + (((M : ℝ) * (n : ℝ) : ℝ) : EReal)) 0 :=
          add_le_add (le_max_right _ _) (le_max_right _ _)

section Measurability

variable [MeasurableSpace Ω]

private lemma measurable_finset_sup_nnreal {ι : Type*} (s : Finset ι)
    (f : ι → Ω → ℝ≥0) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => s.sup fun i => f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sup_empty] using measurable_const
  | insert a s ha ih =>
    have heq : (fun ω => (insert a s).sup fun i => f i ω) =
        fun ω => f a ω ⊔ s.sup fun i => f i ω := by
      funext ω; exact Finset.sup_insert
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).sup
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_orbitProduct_entry {T : Ω → Ω} (hTm : Measurable T)
    {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ i j, Measurable fun ω => X ω i j)
    (n : ℕ) (i j : Fin d) :
    Measurable (fun ω => orbitProduct T X n ω i j) := by
  induction n generalizing i j with
  | zero =>
    change Measurable fun _ : Ω => (1 : Matrix (Fin d) (Fin d) ℝ) i j
    exact measurable_const
  | succ n ih =>
    have heq : (fun ω => orbitProduct T X (n + 1) ω i j) =
        fun ω => ∑ k : Fin d, X (T^[n] ω) i k * orbitProduct T X n ω k j := by
      funext ω
      simp only [orbitProduct, Matrix.mul_apply]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    exact ((hX i k).comp (hTm.iterate n)).mul (ih k j)

private lemma measurable_shiftedTrunc {T : Ω → Ω} (hTm : Measurable T)
    {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ i j, Measurable fun ω => X ω i j)
    (M n : ℕ) :
    Measurable (shiftedTrunc T X M n) := by
  have hnn : Measurable (fun ω => ‖orbitProduct T X n ω‖₊) := by
    have heq : (fun ω => ‖orbitProduct T X n ω‖₊) =
        fun ω => Finset.univ.sup fun i : Fin d =>
          ∑ j : Fin d, ‖orbitProduct T X n ω i j‖₊ := by
      funext ω; exact Matrix.linfty_opNNNorm_def _
    rw [heq]
    refine measurable_finset_sup_nnreal Finset.univ _ fun i _ => ?_
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    exact (measurable_orbitProduct_entry hTm hX n i j).nnNorm
  have hlog : Measurable (logNormProduct T X n) :=
    ENNReal.measurable_log.comp (measurable_coe_nnreal_ennreal.comp hnn)
  have hclamp : Measurable (fun x : EReal =>
      (max (x + (((M : ℝ) * (n : ℝ) : ℝ) : EReal)) 0).toReal) := by
    refine EReal.measurable_of_measurable_real ?_
    have hfun : (fun p : ℝ =>
        (max ((p : EReal) + (((M : ℝ) * (n : ℝ) : ℝ) : EReal)) 0).toReal) =
        fun p : ℝ => max (p + (M : ℝ) * (n : ℝ)) 0 := by
      funext p
      rw [← EReal.coe_add, ← EReal.coe_zero]
      rcases le_total (p + (M : ℝ) * (n : ℝ)) 0 with h | h
      · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), max_eq_right h, EReal.toReal_coe]
      · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), max_eq_left h, EReal.toReal_coe]
    rw [hfun]
    exact (measurable_id.add measurable_const).max measurable_const
  exact hclamp.comp hlog

private lemma integrable_shiftedTrunc {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ i j, Measurable fun ω => X ω i j)
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) (M n : ℕ) :
    Integrable (shiftedTrunc T X M n) μ := by
  have hdom : Integrable (fun ω =>
      birkhoffSum T (fun y => Real.posLog ‖X y‖) n ω + (M : ℝ) * (n : ℝ)) μ :=
    (MathlibExt.Probability.BirkhoffErgodicL1.integrable_birkhoffSum_of_measurePreserving
      hT hlog n).add (integrable_const _)
  refine hdom.mono' (measurable_shiftedTrunc hT.measurable hX M n).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (shiftedTrunc_nonneg T X M n ω), ← EReal.coe_le_coe_iff,
    coe_shiftedTrunc, EReal.coe_add]
  refine max_le ?_ ?_
  · exact add_le_add (logNormProduct_le_birkhoffSum_posLog T X n ω) le_rfl
  · have hb_nn : 0 ≤ birkhoffSum T (fun y => Real.posLog ‖X y‖) n ω := by
      unfold birkhoffSum
      exact Finset.sum_nonneg fun k _ => Real.posLog_nonneg
    have hMn_nn : (0 : ℝ) ≤ (M : ℝ) * (n : ℝ) := by positivity
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith

end Measurability

/-! ### Section 3: Scaling identity and deterministic `EReal` limit passage -/

private lemma coe_shiftedTrunc_div_sub (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M : ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ((shiftedTrunc T X M n ω / (n : ℝ) - (M : ℝ) : ℝ) : EReal) =
      max ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) ((-(M : ℝ) : ℝ) : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : (0 : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le)
  have hrew : shiftedTrunc T X M n ω / (n : ℝ) - (M : ℝ) =
      (n : ℝ)⁻¹ * shiftedTrunc T X M n ω + (-(M : ℝ)) := by ring
  rw [hrew, EReal.coe_add, EReal.coe_mul, coe_shiftedTrunc]
  have hmul_mono : Monotone (fun x : EReal => (((n : ℝ)⁻¹ : ℝ) : EReal) * x) :=
    fun a b hab => mul_le_mul_of_nonneg_left hab hinv_nn
  rw [hmul_mono.map_max,
    EReal.left_distrib_of_nonneg_of_ne_top hinv_nn (EReal.coe_ne_top _), mul_zero]
  have hcancel : (((n : ℝ)⁻¹ : ℝ) : EReal) * (((M : ℝ) * (n : ℝ) : ℝ) : EReal) =
      ((M : ℝ) : EReal) := by
    rw [← EReal.coe_mul]
    congr 1
    field_simp [hn_pos.ne']
  rw [hcancel]
  have hadd_mono : Monotone (fun x : EReal => x + ((-(M : ℝ) : ℝ) : EReal)) :=
    fun a b hab => add_le_add hab le_rfl
  rw [hadd_mono.map_max, zero_add, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
    add_zero]

private lemma tendsto_of_tendsto_max_neg_nat (a : ℕ → EReal) (g : ℕ → ℝ)
    (hconv : ∀ M : ℕ, Tendsto (fun n => max (a n) ((-(M : ℝ) : ℝ) : EReal)) atTop
      (𝓝 ((g M : ℝ) : EReal))) :
    Tendsto a atTop (𝓝 (⨅ M : ℕ, ((g M : ℝ) : EReal))) := by
  set γ : EReal := ⨅ M : ℕ, ((g M : ℝ) : EReal)
  have hγ_lt_top : γ < ⊤ := lt_of_le_of_lt (iInf_le _ 0) (EReal.coe_lt_top (g 0))
  by_cases hbot : γ = ⊥
  · rw [hbot, EReal.tendsto_nhds_bot_iff_real]
    intro x
    have hlt : γ < (x : EReal) := by rw [hbot]; exact EReal.bot_lt_coe x
    obtain ⟨M, hM⟩ := iInf_lt_iff.mp hlt
    have hev : ∀ᶠ n in atTop, max (a n) ((-(M : ℝ) : ℝ) : EReal) < (x : EReal) :=
      (hconv M).eventually (Iio_mem_nhds hM)
    filter_upwards [hev] with n hn
    exact lt_of_le_of_lt (le_max_left _ _) hn
  · set L : ℝ := γ.toReal
    have hγ_eq : γ = (L : EReal) := (EReal.coe_toReal hγ_lt_top.ne hbot).symm
    set M : ℕ := ⌈-L⌉₊ + 1
    have hnegM_lt_L : -(M : ℝ) < L := by
      have hceil : -L ≤ (⌈-L⌉₊ : ℝ) := Nat.le_ceil (-L)
      have hM_cast : (M : ℝ) = (⌈-L⌉₊ : ℝ) + 1 := by simp [M]
      linarith
    have hL_le_gM : L ≤ g M := by
      have hle : γ ≤ ((g M : ℝ) : EReal) := iInf_le _ M
      rwa [hγ_eq, EReal.coe_le_coe_iff] at hle
    have hnegM_lt_gM : ((-(M : ℝ) : ℝ) : EReal) < ((g M : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le hnegM_lt_L hL_le_gM)
    have hev : ∀ᶠ n in atTop, ((-(M : ℝ) : ℝ) : EReal) < max (a n) ((-(M : ℝ) : ℝ) : EReal) :=
      (hconv M).eventually (Ioi_mem_nhds hnegM_lt_gM)
    have ha_eq : ∀ᶠ n in atTop, max (a n) ((-(M : ℝ) : ℝ) : EReal) = a n := by
      filter_upwards [hev] with n hn
      rcases le_total (a n) ((-(M : ℝ) : ℝ) : EReal) with hle | hle
      · rw [max_eq_right hle] at hn
        exact absurd hn (lt_irrefl _)
      · exact max_eq_left hle
    have ha : Tendsto a atTop (𝓝 ((g M : ℝ) : EReal)) := (hconv M).congr' ha_eq
    have hgM_eq : ((g M : ℝ) : EReal) = γ := by
      refine le_antisymm (le_iInf fun k => ?_) (iInf_le _ M)
      exact le_of_tendsto_of_tendsto ha (hconv k)
        (Eventually.of_forall fun n => le_max_left _ _)
    rwa [hgM_eq] at ha

/-! ### Section 4: The Furstenberg–Kesten theorem -/

/-- **Furstenberg–Kesten Theorem** (Furstenberg & Kesten 1960; Karlsson §1.5; Cohen 1982,
Theorem 4.1(v)):
Let `T` preserve the probability measure `μ`, let `X : Ω → Matrix (Fin d) (Fin d) ℝ` be entrywise
measurable, and assume `∫ log⁺ ‖X ω‖ dμ < ∞`. Then there exists `γ : Ω → EReal` such that for
`μ`-almost every `ω`, `γ ω < ∞` and `n⁻¹ * log ‖X(T^{n-1} ω) ⋯ X(ω)‖ → γ ω` in `EReal`;
moreover, if `T` is ergodic then `γ` is `μ`-almost surely constant. -/
theorem furstenberg_kesten [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) :
    ∃ γ : Ω → EReal,
      (∀ᵐ ω ∂μ, γ ω < ⊤ ∧
        Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) atTop
          (𝓝 (γ ω))) ∧
      (Ergodic T μ → ∃ c : EReal, ∀ᵐ ω ∂μ, γ ω = c) := by
  have hking : ∀ M : ℕ, ∃ h : Ω → ℝ, Integrable h μ ∧ (∀ᵐ ω ∂μ, h (T ω) = h ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => shiftedTrunc T X M n ω / (n : ℝ)) atTop (𝓝 (h ω)) :=
    fun M => StatMech.KingmanSigned.exists_invariant_limit_of_nonneg hT
      (integrable_shiftedTrunc hT hX hlog M)
      (fun n => Eventually.of_forall (shiftedTrunc_nonneg T X M n))
      (fun m n => Eventually.of_forall (shiftedTrunc_subadditive T X M m n))
  choose h_lim h_int h_inv h_tend using hking
  let g : ℕ → Ω → ℝ := fun M ω => h_lim M ω - (M : ℝ)
  let γ : Ω → EReal := fun ω => ⨅ M : ℕ, ((g M ω : ℝ) : EReal)
  refine ⟨γ, ?_, ?_⟩
  · have hall : ∀ᵐ ω ∂μ, ∀ M : ℕ,
        Tendsto (fun n : ℕ => shiftedTrunc T X M n ω / (n : ℝ)) atTop (𝓝 (h_lim M ω)) :=
      ae_all_iff.mpr h_tend
    filter_upwards [hall] with ω hω
    refine ⟨lt_of_le_of_lt (iInf_le _ 0) (EReal.coe_lt_top (g 0 ω)), ?_⟩
    refine tendsto_of_tendsto_max_neg_nat
      (fun n => (((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) (fun M => g M ω) ?_
    intro M
    have hsub : Tendsto (fun n : ℕ => shiftedTrunc T X M n ω / (n : ℝ) - (M : ℝ)) atTop
        (𝓝 (g M ω)) := (hω M).sub_const (M : ℝ)
    have hcoe : Tendsto (fun n : ℕ => ((shiftedTrunc T X M n ω / (n : ℝ) - (M : ℝ) : ℝ) : EReal))
        atTop (𝓝 ((g M ω : ℝ) : EReal)) := EReal.tendsto_coe.mpr hsub
    refine hcoe.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact coe_shiftedTrunc_div_sub T X M hn ω
  · intro hErg
    have hconst : ∀ M : ℕ, ∃ cM : ℝ, ∀ᵐ ω ∂μ, h_lim M ω = cM := fun M => by
      obtain ⟨cM, hcM⟩ :=
        hErg.ae_eq_const_of_ae_eq_comp_ae (h_int M).aestronglyMeasurable (h_inv M)
      exact ⟨cM, hcM⟩
    choose c_real hc_real using hconst
    refine ⟨⨅ M : ℕ, (((c_real M - (M : ℝ) : ℝ) : EReal)), ?_⟩
    have hall : ∀ᵐ ω ∂μ, ∀ M : ℕ, h_lim M ω = c_real M := ae_all_iff.mpr hc_real
    filter_upwards [hall] with ω hω
    change (⨅ M : ℕ, ((h_lim M ω - (M : ℝ) : ℝ) : EReal)) = _
    congr 1
    funext M
    rw [hω M]

end MathlibExt.Dynamics.Ergodic.FurstenbergKesten
