/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.NewmanSubGaussian
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalTwoPointTightness
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeBoxCLT

/-!
# Exponential Moments of Critical Box Magnetizations

In the infinite-volume free state of the nearest-neighbour Ising model on `ℤ^d`:

* `freeState_mgf_le`: for every `β ≥ 0`, finite `A` and real `t`,
  `⟨exp (t M_A)⟩ ≤ exp (t² ⟨M_A²⟩ / 2)`, the finite-graph Newman bound
  (`setMagnetization_mgf_le`) carried through the box limit.
* `critical_boxMagnetization_sq_le`: at `β_c`, `d ≥ 3`, `R ≥ 2`,
  `⟨M_{B_R}²⟩ ≤ 10^d (2R+1)^d χ_R`, where `B_R = [-R, R]^d` and `χ_R = ∑_{B_R} G`, from the
  doubling bound `χ_{2R} ≤ 10^d χ_R` (`critical_boxMass_le`).
* `critical_boxMagnetization_mgf_le`: hence, with `σ_R² = (2R+1)^d χ_R`,
  `⟨exp (s M_{B_R} / σ_R)⟩ ≤ exp (10^d s² / 2)` uniformly in `R ≥ 2`.

The last bound is the uniform local exponential-moment input that Z. Qiu (arXiv:2612.26587)
assumes, alongside reflection positivity, to obtain `O(3)` invariance of all moments of the
critical spin-field limits on `ℤ³`. It is stated here for every `d ≥ 3`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling

open Finset MeasureTheory Filter Topology
open StatMech.Lattice StatMech.Percolation StatMech.Ising StatMech.Ising.Infrared
open StatMech.Ising.Triviality StatMech.Ising.Criticality

variable {d : ℕ}

/-- The magnetization `M_A(ω) = ∑_{x ∈ A} σ_x(ω)` of a finite set of sites. -/
noncomputable def latticeMagnetization (A : Finset (Site d)) (ω : ConfigSpace (Site d)) : ℝ :=
  ∑ x ∈ A, spin ω x

lemma continuous_latticeMagnetization (A : Finset (Site d)) :
    Continuous (latticeMagnetization A) := by
  unfold latticeMagnetization
  exact continuous_finsetSum _ fun x _ => continuous_spin_apply x

lemma eventually_subset_boxFinset (A : Finset (Site d)) :
    ∀ᶠ n : ℕ in atTop, A ⊆ boxFinset d n := by
  have hpt : ∀ x ∈ A, ∀ᶠ n : ℕ in atTop, x ∈ boxFinset d n := by
    intro x _
    filter_upwards [eventually_ge_atTop (∑ i, (x i).natAbs)] with n hn
    rw [mem_boxFinset, mem_box]
    intro i
    exact (Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hn
  filter_upwards [(Filter.eventually_all_finset A).mpr hpt] with n hn
  exact fun x hx => hn x hx

/-- The magnetization of the glued box configuration is a vertex-set magnetization of the box
graph. -/
lemma latticeMagnetization_glue {n : ℕ} {A : Finset (Site d)} (hA : A ⊆ boxFinset d n)
    (ω : ConfigSpace {x // x ∈ boxFinset d n}) :
    latticeMagnetization A (glue (minusField d) (isingCfgEquiv (ivBoxEquiv d n) ω)) =
      setMagnetization (Finset.univ.filter fun y : {x // x ∈ boxFinset d n} => y.1 ∈ A) ω := by
  unfold latticeMagnetization setMagnetization
  have hmap : (Finset.univ.filter fun y : {x // x ∈ boxFinset d n} => y.1 ∈ A).map
      (Function.Embedding.subtype _) = A := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hA hx⟩, hx, rfl⟩
  conv_lhs => rw [← hmap]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact spin_glue_ivBox ω y.2

/-- Newman's bound in a free box. -/
lemma freeMeasure_mgf_le {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} {A : Finset (Site d)}
    (hA : A ⊆ boxFinset d n) (t : ℝ) :
    ∫ ω, Real.exp (t * latticeMagnetization A ω)
        ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) ≤
      Real.exp (t ^ 2 * (∫ ω, latticeMagnetization A ω ^ 2
        ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d)))) / 2) := by
  rw [integral_freeMeasure_eq_graphS, integral_freeMeasure_eq_graphS]
  simp only [latticeMagnetization_glue hA]
  exact setMagnetization_mgf_le _ hβ _ t

/-- **Newman's sub-Gaussian bound in the infinite-volume free state.** For every `d`, every
`β ≥ 0` and every finite set of sites `A`, `⟨e^{t M_A}⟩ ≤ exp (t² ⟨M_A²⟩ / 2)`. -/
theorem freeState_mgf_le {β : ℝ} (hβ : 0 ≤ β) (A : Finset (Site d)) (t : ℝ) :
    ∫ ω, Real.exp (t * latticeMagnetization A ω)
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) ≤
      Real.exp (t ^ 2 * (∫ ω, latticeMagnetization A ω ^ 2
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) / 2) := by
  obtain ⟨φ, hφ, hweak⟩ := freeState_isInfiniteVolumeState d β 0
  have hc1 : Continuous fun ω => Real.exp (t * latticeMagnetization A ω) :=
    (continuous_const.mul (continuous_latticeMagnetization A)).rexp
  have hc2 : Continuous fun ω => latticeMagnetization A ω ^ 2 :=
    (continuous_latticeMagnetization A).pow 2
  have h1 := hweak.tendsto_integral
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc1⟩)
  have h2 := hweak.tendsto_integral
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc2⟩)
  simp only [Function.comp_apply, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk] at h1 h2
  have h2' := (Real.continuous_exp.tendsto _).comp
    (((h2.const_mul (t ^ 2)).div_const 2))
  refine le_of_tendsto_of_tendsto h1 h2' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_subset_boxFinset A)] with k hk
  exact freeMeasure_mgf_le hβ hk t

/-! ## Critical box magnetizations -/

lemma card_symBox (d R : ℕ) : (symBox d R).card = (2 * R + 1) ^ d := by
  simp only [symBox, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ,
    Fintype.card_fin]
  have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [this]

lemma freeState_integrable_of_continuous {β : ℝ} {F : ConfigSpace (Site d) → ℝ}
    (hF : Continuous F) : Integrable F (freeState d β 0 : Measure (ConfigSpace (Site d))) :=
  (BoundedContinuousFunction.mkOfCompact (⟨F, hF⟩ : C(ConfigSpace (Site d), ℝ))).integrable _

/-- `⟨M_A²⟩_{β_c} = ∑_{x, y ∈ A} G (x - y)`. -/
lemma critical_magnetization_sq_eq (hd : 2 < d) (A : Finset (Site d)) :
    ∫ ω, latticeMagnetization A ω ^ 2
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) =
      ∑ x ∈ A, ∑ y ∈ A, critG d (x - y) := by
  have hsq : (fun ω => latticeMagnetization A ω ^ 2) =
      fun ω => ∑ x ∈ A, ∑ y ∈ A, spin ω x * spin ω y := by
    funext ω
    unfold latticeMagnetization
    rw [sq, Finset.sum_mul_sum]
  rw [hsq, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    freeState_integrable_of_continuous (continuous_spin_mul_spin x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ =>
    freeState_integrable_of_continuous (continuous_spin_mul_spin x y)]
  exact Finset.sum_congr rfl fun y _ => (criticalTwoPoint_eq_integral hd x y).symm

lemma critical_row_sum_le (hd : 2 < d) (R : ℕ) {x : Site d} (hx : x ∈ symBox d R) :
    ∑ y ∈ symBox d R, critG d (x - y) ≤ boxSum (critG d) (2 * R) := by
  classical
  have hinj : Set.InjOn (fun y : Site d => x - y) ↑(symBox d R) :=
    fun a _ b _ h => sub_right_injective h
  rw [← Finset.sum_image (f := critG d) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => critG_nonneg (by omega) z
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  rw [mem_symBox] at hx hy ⊢
  intro i
  have h1 := hx i
  have h2 := hy i
  simp only [Pi.sub_apply]
  rw [abs_le] at h1 h2 ⊢
  push_cast
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Second moment of a critical box magnetization.** For `R ≥ 2`,
`⟨M_{B_R}²⟩_{β_c} ≤ 10^d (2R+1)^d χ_R`, where `B_R = [-R, R]^d` and `χ_R = ∑_{B_R} G`. -/
theorem critical_boxMagnetization_sq_le (hd : 2 < d) {R : ℕ} (hR : 2 ≤ R) :
    ∫ ω, latticeMagnetization (symBox d R) ω ^ 2
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) ≤
      10 ^ d * ((2 * R + 1 : ℕ) : ℝ) ^ d * boxSum (critG d) R := by
  rw [critical_magnetization_sq_eq hd]
  have hpos := critical_boxSum_pos (d := d) (by omega) R
  have hmass := critical_boxMass_le hd hR 2
  rw [div_le_iff₀ hpos] at hmass
  have hmass' : boxSum (critG d) (2 * R) ≤ 10 ^ d * boxSum (critG d) R := by
    have : ((4 * 2 + 2 : ℕ) : ℝ) = 10 := by norm_num
    rw [this] at hmass
    linarith
  calc ∑ x ∈ symBox d R, ∑ y ∈ symBox d R, critG d (x - y)
      ≤ ∑ _x ∈ symBox d R, boxSum (critG d) (2 * R) :=
        Finset.sum_le_sum fun x hx => critical_row_sum_le hd R hx
    _ = ((2 * R + 1 : ℕ) : ℝ) ^ d * boxSum (critG d) (2 * R) := by
        rw [Finset.sum_const, card_symBox, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d * (10 ^ d * boxSum (critG d) R) :=
        mul_le_mul_of_nonneg_left hmass' (by positivity)
    _ = _ := by ring

/-- The block normalization `σ_R² = (2R+1)^d χ_R`. -/
noncomputable def blockScale (d R : ℕ) : ℝ := ((2 * R + 1 : ℕ) : ℝ) ^ d * boxSum (critG d) R

lemma blockScale_pos (hd : 2 ≤ d) (R : ℕ) : 0 < blockScale d R := by
  have := critical_boxSum_pos (d := d) hd R
  unfold blockScale
  positivity

/-- **Uniform exponential moments of critical box magnetizations.** For `d ≥ 3`, every `R ≥ 2`
and every real `s`, in the critical infinite-volume free state,
`⟨exp (s M_{B_R} / σ_R)⟩ ≤ exp (10^d s² / 2)` with `σ_R² = (2R+1)^d χ_R`. The bound does not
depend on `R`. -/
theorem critical_boxMagnetization_mgf_le (hd : 2 < d) {R : ℕ} (hR : 2 ≤ R) (s : ℝ) :
    ∫ ω, Real.exp (s * latticeMagnetization (symBox d R) ω / Real.sqrt (blockScale d R))
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) ≤
      Real.exp (10 ^ d * s ^ 2 / 2) := by
  have hσ := blockScale_pos (d := d) (by omega) R
  have hsq : Real.sqrt (blockScale d R) ^ 2 = blockScale d R := Real.sq_sqrt hσ.le
  have hsqrt_pos : 0 < Real.sqrt (blockScale d R) := Real.sqrt_pos.mpr hσ
  have h := freeState_mgf_le (ising_betaC_pos (by omega : 2 ≤ d)).le (symBox d R)
    (s / Real.sqrt (blockScale d R))
  have hfun : (fun ω => Real.exp (s * latticeMagnetization (symBox d R) ω /
      Real.sqrt (blockScale d R))) = fun ω => Real.exp (s / Real.sqrt (blockScale d R) *
        latticeMagnetization (symBox d R) ω) := by
    funext ω; congr 1; ring
  rw [hfun]
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hm := critical_boxMagnetization_sq_le hd hR
  have hm' : (∫ ω, latticeMagnetization (symBox d R) ω ^ 2
      ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))) ≤
      10 ^ d * blockScale d R := by
    unfold blockScale; linarith
  rw [div_pow, hsq]
  have : s ^ 2 / blockScale d R * (∫ ω, latticeMagnetization (symBox d R) ω ^ 2
      ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))) ≤
      s ^ 2 / blockScale d R * (10 ^ d * blockScale d R) :=
    mul_le_mul_of_nonneg_left hm' (by positivity)
  have hcancel : s ^ 2 / blockScale d R * (10 ^ d * blockScale d R) = 10 ^ d * s ^ 2 := by
    field_simp
  linarith

end StatMech.Ising.Scaling
