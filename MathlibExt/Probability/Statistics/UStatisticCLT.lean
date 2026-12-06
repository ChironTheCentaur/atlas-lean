/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.UStatistic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hoeffding's central limit theorem for U-statistics

This file proves Hoeffding's central limit theorem (`tendstoInDistribution_uStatistic`): for an
i.i.d. sample from a probability measure `μ` and a symmetric square-integrable kernel
`h : (Fin m → α) → ℝ`, the normalized U-statistic `√n (U_n - θ)` converges in distribution to
`N(0, m² σ₁²)`, where `θ = E h` and `σ₁² = Var h₁` is the variance of the first Hoeffding
projection `hoeffdingProj μ h 1`.

## Proof overview

1. The degenerate degree `m = 0` case is handled directly (`U_n = θ` identically, limit `δ₀`).
2. For `m ≥ 1`, all finite sample spaces `(Fin n → α, μ^⊗n)` are coupled on the single infinite
   product space `(ℕ → α, P := Measure.infinitePi (fun _ => μ))` via prefix projections.
3. Passing to a measurable modification `g'` of `a ↦ hoeffdingProj μ h 1 (fun _ => a)`, the
   standard one-dimensional CLT (`tendstoInDistribution_inv_sqrt_mul_sum_sub`) gives convergence
   in distribution of the Hájek projection `X_n = √n (Ĥ_n - θ)` to `N(0, m² σ₁²)`.
4. By `tendsto_mul_integral_sq_uStatistic_sub_hajekProjection` and Markov's inequality, the
   remainder `Y_n - X_n = √n (U_n - Ĥ_n)` converges to `0` in probability, so
   `tendstoInDistribution_of_tendstoInMeasure_sub` transfers the limit to `Y_n`.
5. Pushing forward along the measure-preserving prefix projections recovers the statement on
   `Measure.pi fun _ : Fin n => μ`.

## References

* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948), 293–325, §7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

namespace ProbabilityTheory

private lemma measurePreserving_prefix {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → α) (i : Fin n) => ω i)
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.pi fun _ : Fin n => μ) where
  measurable := Measurable.of_eval fun i : Fin n => measurable_pi_apply (i : ℕ)
  map_eq := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

private lemma measurePreserving_coord {α I J : Type*} [MeasurableSpace α]
    [Fintype I] [Fintype J] (μ : Measure α) [IsProbabilityMeasure μ] (f : I ↪ J) :
    MeasurePreserving (fun x : J → α => x ∘ f)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (f j)), ?_⟩
  have hind : iIndepFun (fun i (x : J → α) => x i) (Measure.pi fun _ => μ) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hmap := (hind.precomp f.injective).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (f j)).aemeasurable)
  simpa only [Function.comp_def, (measurePreserving_eval (fun _ : J => μ) _).map_eq]
    using hmap

private lemma integral_hoeffdingProj_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    {h : (Fin m → α) → ℝ} (hh : MemLp h 2 (Measure.pi fun _ => μ)) :
    ∫ y, hoeffdingProj μ h 1 y ∂(Measure.pi fun _ : Fin 1 => μ) =
      ∫ y, h y ∂(Measure.pi fun _ => μ) := by
  let J : (Fin 1 → α) × (Fin (m - 1) → α) → (Fin m → α) := fun p j =>
    if hj : (j : ℕ) < 1 then p.1 ⟨j, hj⟩ else p.2 ⟨j - 1, by have := j.isLt; omega⟩
  let e : Fin 1 ⊕ Fin (m - 1) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  have hp : MeasurePreserving J
      ((Measure.pi fun _ : Fin 1 => μ).prod (Measure.pi fun _ : Fin (m - 1) => μ))
      (Measure.pi fun _ : Fin m => μ) := by
    have hp0 := (measurePreserving_piCongrLeft (fun _ : Fin m => μ) e).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 1 ⊕ Fin (m - 1) => μ))
    convert hp0 using 1
    funext p j
    obtain ⟨i, rfl⟩ := e.surjective j
    cases i with
    | inl i =>
      rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
      have hsymm_inl :
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin (m - 1) => α)).symm p
            (Sum.inl i) = p.1 i := rfl
      rw [hsymm_inl]
      simpa [J, e, Equiv.trans_apply, finSumFinEquiv] using congrArg p.1 (Subsingleton.elim 0 i)
    | inr i =>
      rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
      simp [J, e, Equiv.trans_apply, finSumFinEquiv]
      rfl
  have hH : MemLp (fun p => h (J p)) 2
      ((Measure.pi fun _ : Fin 1 => μ).prod (Measure.pi fun _ : Fin (m - 1) => μ)) :=
    hh.comp_measurePreserving hp
  calc
    ∫ y, hoeffdingProj μ h 1 y ∂(Measure.pi fun _ : Fin 1 => μ)
        = ∫ p, h (J p) ∂((Measure.pi fun _ : Fin 1 => μ).prod
            (Measure.pi fun _ : Fin (m - 1) => μ)) :=
          (integral_prod (fun p => h (J p)) (hH.integrable one_le_two)).symm
    _ = ∫ y, h y ∂(Measure.pi fun _ => μ) := by
          rw [← integral_map hp.aemeasurable (hp.map_eq.symm ▸ hh.aestronglyMeasurable),
            hp.map_eq]

private lemma memLp_uStatistic {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m n : ℕ}
    {h : (Fin m → α) → ℝ} (hh : MemLp h 2 (Measure.pi fun _ => μ)) :
    MemLp (uStatistic h) 2 (Measure.pi fun _ : Fin n => μ) := by
  classical
  have hfun : uStatistic h = fun x : Fin n → α =>
      (∑ f : Fin m ↪ Fin n, h (x ∘ f)) * ((n.descFactorial m : ℝ)⁻¹) := by
    funext x
    rw [uStatistic, div_eq_mul_inv]
  rw [hfun]
  exact (memLp_finsetSum Finset.univ (fun f _ =>
    hh.comp_measurePreserving (measurePreserving_coord μ f))).mul_const _

private lemma memLp_hajekProjection {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 ≤ m)
    {h : (Fin m → α) → ℝ} (hsymm : ∀ (σ : Equiv.Perm (Fin m)) y, h (y ∘ σ) = h y)
    (hh : MemLp h 2 (Measure.pi fun _ => μ)) :
    MemLp (hajekProjection μ h) 2 (Measure.pi fun _ : Fin n => μ) := by
  have hG := memLp_hoeffdingProj_one μ hm hh
  let θ := ∫ y, h y ∂(Measure.pi fun _ => μ)
  have hfun : hajekProjection μ h = fun x : Fin n → α =>
      θ + ((m : ℝ) / n) * ∑ i : Fin n, (hoeffdingProj μ h 1 (fun _ => x i) - θ) :=
    funext fun x => hajekProjection_eq_of_symm μ hsymm x
  rw [hfun]
  have hterm (i : Fin n) : MemLp (fun x : Fin n → α => hoeffdingProj μ h 1 (fun _ => x i) - θ)
      2 (Measure.pi fun _ : Fin n => μ) := by
    let g : Fin 1 ↪ Fin n := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
    exact (hG.comp_measurePreserving (measurePreserving_coord μ g)).sub (memLp_const θ)
  exact (memLp_const θ).add ((memLp_finsetSum Finset.univ (fun i _ => hterm i)).const_mul _)

/-- **Hoeffding's central limit theorem** (1948, §7): for an i.i.d. sample from `μ` and a
symmetric square-integrable kernel `h` of degree `m`, `√n (U_n - θ)` converges in distribution
to `N(0, m² σ₁²)`, where `θ = E h` and `σ₁² = Var h₁`. -/
public theorem tendstoInDistribution_uStatistic {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ} {h : (Fin m → α) → ℝ}
    (hsymm : ∀ (σ : Equiv.Perm (Fin m)) y, h (y ∘ σ) = h y)
    (hh : MemLp h 2 (Measure.pi fun _ => μ)) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) =>
        √n * (uStatistic h x - ∫ y, h y ∂(Measure.pi fun _ => μ)))
      Filter.atTop id (fun n => Measure.pi fun _ : Fin n => μ)
      (gaussianReal 0
        ((m : ℝ) ^ 2 * Var[hoeffdingProj μ h 1; Measure.pi fun _ : Fin 1 => μ]).toNNReal) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a, rfl⟩ : ∃ a, h = fun _ => a :=
      ⟨h Fin.elim0, funext fun y => congrArg h (Subsingleton.elim _ _)⟩
    have hint : ∫ y : Fin 0 → α, (fun _ => a) y ∂(Measure.pi fun _ => μ) = a := by
      rw [integral_const, probReal_univ, one_smul]
    have hu (n : ℕ) (x : Fin n → α) : uStatistic (fun _ : Fin 0 → α => a) x = a := by
      classical
      simp [uStatistic, Nat.descFactorial_zero]
    have hzero : (fun (n : ℕ) (x : Fin n → α) =>
        √n * (uStatistic (fun _ : Fin 0 → α => a) x -
          ∫ y, (fun _ : Fin 0 → α => a) y ∂(Measure.pi fun _ => μ))) =
        fun _ _ => (0 : ℝ) := by
      funext n x
      rw [hu, hint, sub_self, mul_zero]
    rw [hzero]
    refine ⟨fun _ => aemeasurable_const, aemeasurable_id, ?_⟩
    refine tendsto_const_nhds.congr fun n => Subtype.ext ?_
    simp [Measure.map_const, gaussianReal_zero_var]
  · have hm1 : 1 ≤ m := hm
    set θ : ℝ := ∫ y, h y ∂(Measure.pi fun _ => μ)
    set σ₁sq : ℝ := Var[hoeffdingProj μ h 1; Measure.pi fun _ : Fin 1 => μ]
    set P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => μ
    let proj : (n : ℕ) → (ℕ → α) → (Fin n → α) := fun _ ω i => ω i
    have hproj (n : ℕ) : MeasurePreserving (proj n) P (Measure.pi fun _ : Fin n => μ) :=
      measurePreserving_prefix μ n
    let e1 := (measurePreserving_funUnique μ (Fin 1)).symm
    let g : α → ℝ := fun a => hoeffdingProj μ h 1 (fun _ => a)
    have hG : MemLp (hoeffdingProj μ h 1) 2 (Measure.pi fun _ : Fin 1 => μ) :=
      memLp_hoeffdingProj_one μ hm1 hh
    have hG_int : ∫ y, hoeffdingProj μ h 1 y ∂(Measure.pi fun _ : Fin 1 => μ) = θ :=
      integral_hoeffdingProj_one μ hm1 hh
    have hg : MemLp g 2 μ := hG.comp_measurePreserving e1
    have hg_int : ∫ a, g a ∂μ = θ := by
      have h1 : ∫ a, g a ∂μ = ∫ y, hoeffdingProj μ h 1 y ∂(Measure.pi fun _ : Fin 1 => μ) :=
        e1.integral_comp' (hoeffdingProj μ h 1)
      exact h1.trans hG_int
    have hg_var : Var[g; μ] = σ₁sq :=
      e1.variance_fun_comp hG.aemeasurable
    let g' : α → ℝ := hg.aemeasurable.mk g
    have hg'_meas : Measurable g' := hg.aemeasurable.measurable_mk
    have hg_ae : g =ᵐ[μ] g' := hg.aemeasurable.ae_eq_mk
    have hg'_memLp : MemLp g' 2 μ := hg.ae_eq hg_ae
    have hg'_int : ∫ a, g' a ∂μ = θ := (integral_congr_ae hg_ae.symm).trans hg_int
    have hg'_var : Var[g'; μ] = σ₁sq := (variance_congr hg_ae.symm).trans hg_var
    let Z' : ℕ → (ℕ → α) → ℝ := fun k ω => g' (ω k)
    have hmp_eval (k : ℕ) : MeasurePreserving (Function.eval k) P μ :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k
    have hind : iIndepFun Z' P := iIndepFun_infinitePi fun _ => hg'_meas
    have hident (k : ℕ) : IdentDistrib (Z' k) (Z' 0) P P := by
      have hm_k : AEMeasurable (Z' k) P :=
        (hg'_meas.comp (measurable_pi_apply k)).aemeasurable
      have hm_0 : AEMeasurable (Z' 0) P :=
        (hg'_meas.comp (measurable_pi_apply 0)).aemeasurable
      refine ⟨hm_k, hm_0, ?_⟩
      change P.map (g' ∘ Function.eval k) = P.map (g' ∘ Function.eval 0)
      rw [← Measure.map_map hg'_meas (measurable_pi_apply k),
        ← Measure.map_map hg'_meas (measurable_pi_apply 0),
        (hmp_eval k).map_eq, (hmp_eval 0).map_eq]
    have hZ0_memLp : MemLp (Z' 0) 2 P := hg'_memLp.comp_measurePreserving (hmp_eval 0)
    have hZ0_int : ∫ ω, Z' 0 ω ∂P = θ := by
      have h1 : ∫ ω, Z' 0 ω ∂P = ∫ a, g' a ∂μ := by
        rw [← integral_map (hmp_eval 0).aemeasurable
          ((hmp_eval 0).map_eq.symm ▸ hg'_memLp.aestronglyMeasurable), (hmp_eval 0).map_eq]
      exact h1.trans hg'_int
    have hZ0_var : Var[Z' 0; P] = σ₁sq :=
      ((hmp_eval 0).variance_fun_comp hg'_meas.aemeasurable).trans hg'_var
    have hlaw_id : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[Z' 0; P].toNNReal)
        (gaussianReal 0 σ₁sq.toNNReal) := by
      rw [hZ0_var]
      exact ⟨aemeasurable_id, Measure.map_id⟩
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hlaw_id hZ0_memLp hind hident
    have hscaled := hclt.continuous_comp (g := fun t => (m : ℝ) * t) (continuous_const_mul _)
    set L : Measure ℝ := gaussianReal 0 ((m : ℝ) ^ 2 * σ₁sq).toNNReal
    have hlim_map : (gaussianReal 0 σ₁sq.toNNReal).map (fun t => (m : ℝ) * t) = L.map id := by
      rw [Measure.map_id, gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.eq
      have hσ : 0 ≤ σ₁sq := variance_nonneg _ _
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', max_eq_left hσ,
        max_eq_left (mul_nonneg (sq_nonneg (m : ℝ)) hσ)]
    have hX' : TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → α) =>
          (m : ℝ) * ((√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Z' k ω - (n : ℝ) * θ)))
        atTop id (fun _ => P) L := by
      refine ⟨fun n => by simpa only [hZ0_int, Function.comp_def] using
        hscaled.forall_aemeasurable n, aemeasurable_id, ?_⟩
      have ht := hscaled.tendsto
      have hlim_eq :
          (⟨(gaussianReal 0 σ₁sq.toNNReal).map ((fun t => (m : ℝ) * t) ∘ id), inferInstance⟩ :
              ProbabilityMeasure ℝ) =
          ⟨L.map id, inferInstance⟩ :=
        Subtype.ext hlim_map
      rw [hlim_eq] at ht
      exact ht.congr fun n =>
        Subtype.ext (by simp only [hZ0_int, Function.comp_def])
    let X : ℕ → (ℕ → α) → ℝ := fun n ω => √(n : ℝ) * (hajekProjection μ h (proj n ω) - θ)
    have hX_eq (n : ℕ) (ω : ℕ → α) :
        X n ω = (m : ℝ) * ((√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, g (ω k) - (n : ℝ) * θ)) := by
      simp only [X]
      rw [hajekProjection_eq_of_symm μ hsymm (proj n ω)]
      change √(n : ℝ) * (θ + (m : ℝ) / n * (∑ i : Fin n, (g (ω i) - θ)) - θ) = _
      rw [add_sub_cancel_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun k => g (ω k)) n]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hcoeff : √(n : ℝ) * ((m : ℝ) / n) = (m : ℝ) * (√(n : ℝ))⁻¹ := by
          field_simp [hsq_pos.ne', hn_ne]
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [← mul_assoc, hcoeff, mul_assoc]
    have hX'X (n : ℕ) :
        (fun ω => (m : ℝ) * ((√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Z' k ω - (n : ℝ) * θ)))
          =ᵐ[P] X n := by
      have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, g (ω k) = g' (ω k) :=
        ae_all_iff.mpr fun k => (hmp_eval k).quasiMeasurePreserving.ae_eq_comp hg_ae
      filter_upwards [hall] with ω hω
      rw [hX_eq n ω]
      congr 3
      exact (Finset.sum_congr rfl fun k _ => hω k).symm
    have hX : TendstoInDistribution X atTop id (fun _ => P) L :=
      hX'.congr hX'X EventuallyEq.rfl
    let F : (n : ℕ) → (Fin n → α) → ℝ := fun n x => √(n : ℝ) * (uStatistic h x - θ)
    let Y : ℕ → (ℕ → α) → ℝ := fun n ω => F n (proj n ω)
    have hF_aem (n : ℕ) : AEMeasurable (F n) (Measure.pi fun _ : Fin n => μ) :=
      (((memLp_uStatistic μ hh).sub (memLp_const θ)).const_mul _).aestronglyMeasurable.aemeasurable
    have hY_aem (n : ℕ) : AEMeasurable (Y n) P :=
      (hF_aem n).comp_quasiMeasurePreserving (hproj n).quasiMeasurePreserving
    have hDiff_pi (n : ℕ) :
        MemLp (fun x : Fin n → α => uStatistic h x - hajekProjection μ h x) 2
          (Measure.pi fun _ : Fin n => μ) :=
      (memLp_uStatistic μ hh).sub (memLp_hajekProjection μ hm1 hsymm hh)
    have hDiff_P (n : ℕ) : MemLp (fun ω => Y n ω - X n ω) 2 P := by
      have hrew : (fun ω => Y n ω - X n ω) =
          fun ω => √(n : ℝ) * (uStatistic h (proj n ω) - hajekProjection μ h (proj n ω)) := by
        funext ω
        simp only [Y, F, X]
        ring
      rw [hrew]
      exact ((hDiff_pi n).comp_measurePreserving (hproj n)).const_mul (√(n : ℝ))
    have hsq_eq (n : ℕ) :
        ∫ ω, (Y n ω - X n ω) ^ 2 ∂P =
          (n : ℝ) * ∫ x, (uStatistic h x - hajekProjection μ h x) ^ 2
            ∂(Measure.pi fun _ : Fin n => μ) := by
      have hrew : (fun ω => (Y n ω - X n ω) ^ 2) =
          fun ω => (n : ℝ) * (uStatistic h (proj n ω) - hajekProjection μ h (proj n ω)) ^ 2 := by
        funext ω
        simp only [Y, F, X]
        rw [show √(n : ℝ) * (uStatistic h (proj n ω) - θ) -
            √(n : ℝ) * (hajekProjection μ h (proj n ω) - θ) =
            √(n : ℝ) * (uStatistic h (proj n ω) - hajekProjection μ h (proj n ω)) by ring,
          mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [hrew, integral_const_mul]
      congr 1
      have hmap := integral_map (hproj n).aemeasurable
        (f := fun x : Fin n → α => (uStatistic h x - hajekProjection μ h x) ^ 2)
        ((hproj n).map_eq.symm ▸ (hDiff_pi n).integrable_sq.aestronglyMeasurable)
      rw [(hproj n).map_eq] at hmap
      exact hmap.symm
    have hYX : TendstoInMeasure P (Y - X) atTop 0 := by
      rw [tendstoInMeasure_iff_measureReal_norm]
      intro ε hε
      have hlim : Tendsto (fun n : ℕ => ((n : ℝ) *
          ∫ x, (uStatistic h x - hajekProjection μ h x) ^ 2 ∂(Measure.pi fun _ : Fin n => μ)) /
            ε ^ 2) atTop (𝓝 0) := by
        simpa using
          (tendsto_mul_integral_sq_uStatistic_sub_hajekProjection μ hsymm hh).div_const (ε ^ 2)
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim
      have hsub : {ω | ε ≤ ‖(Y - X) n ω - 0‖} ⊆ {ω | ε ^ 2 ≤ (Y n ω - X n ω) ^ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Pi.sub_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
        nlinarith [abs_nonneg (Y n ω - X n ω), sq_abs (Y n ω - X n ω)]
      calc
        P.real {ω | ε ≤ ‖(Y - X) n ω - 0‖}
            ≤ P.real {ω | ε ^ 2 ≤ (Y n ω - X n ω) ^ 2} := measureReal_mono hsub
        _ ≤ (∫ ω, (Y n ω - X n ω) ^ 2 ∂P) / ε ^ 2 := by
            rw [le_div_iff₀' (sq_pos_of_pos hε)]
            exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
              (hDiff_P n).integrable_sq (ε ^ 2)
        _ = _ := by rw [hsq_eq n]
    have hY : TendstoInDistribution Y atTop id (fun _ => P) L :=
      tendstoInDistribution_of_tendstoInMeasure_sub Y id hX hYX hY_aem
    refine ⟨hF_aem, aemeasurable_id, ?_⟩
    refine hY.tendsto.congr fun n => ?_
    apply Subtype.ext
    change P.map (F n ∘ proj n) = (Measure.pi fun _ : Fin n => μ).map (F n)
    rw [← AEMeasurable.map_map_of_aemeasurable ((hproj n).map_eq.symm ▸ hF_aem n)
      (hproj n).aemeasurable, (hproj n).map_eq]

end ProbabilityTheory
