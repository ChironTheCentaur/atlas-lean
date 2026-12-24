/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ZeroFieldCovariance

/-!
# The Covariance of Lipschitz Functions of the Spins

Newman's covariance inequality for associated variables, for the Ising model with ferromagnetic
couplings. Suppose that `F` and `G` are functions of the configuration with
`|F ω - F ω'| ≤ ∑_{x ∈ A} a_x |σ_x - σ'_x|` and `|G ω - G ω'| ≤ ∑_{y ∈ B} b_y |σ_y - σ'_y|`. Then

`|⟨F G⟩ - ⟨F⟩ ⟨G⟩| ≤ ⟨(∑_{x ∈ A} a_x σ_x) (∑_{y ∈ B} b_y σ_y)⟩`   at zero field.

The proof is the FKG inequality for the four increasing functions `∑ a_x σ_x ± F`, `∑ b_y σ_y ± G`.

* `expJ_fkg`: the FKG inequality for `expJ`, any couplings `J ≥ 0` and any field;
* `abs_expJ_cov_le`: the covariance inequality on a finite graph;
* `tendsto_boxExp_continuous`: box expectations of every continuous observable converge to the free
  state;
* `freeState_abs_cov_le`: the covariance inequality for the free state on `ℤ^d`, `β ≥ 0`.

## References

* C. M. Newman, *Normal fluctuations and the FKG inequalities*, Comm. Math. Phys. 74 (1980).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Sharpness
open StatMech.Ising.Criticality
open StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.Transfer

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)} {J : Sym2 V → ℝ}
  {h : V → ℝ}

/-- **FKG inequality** for `expJ`: increasing functions are positively correlated. -/
theorem expJ_fkg (hJ : ∀ e ∈ E, 0 ≤ J e) {F G : ConfigSpace V → ℝ} (hF : Monotone F)
    (hG : Monotone G) :
    expJ E J h F * expJ E J h G ≤ expJ E J h fun s => F s * G s := by
  have hZ := ZJ_pos E J h
  have e : ∀ K : ConfigSpace V → ℝ, expJ E J h K = ∑ s, wJ E J h s / ZJ E J h * K s := fun K => by
    rw [expJ, sum_div]
    exact sum_congr rfl fun s _ => by ring
  rw [e, e, e]
  refine fkg_inequality (fun s => div_nonneg (wJ_nonneg E J h s) hZ.le) ?_ (fun a b => ?_) hF hG
  · rw [← sum_div]; exact div_self hZ.ne'
  · rw [div_mul_div_comm, div_mul_div_comm]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hZ hZ).le
    exact (InterfaceFreeEnergyUpper.wJ_holley_cond E J h h hJ (fun _ => le_rfl) a b).trans_eq
      (mul_comm _ _)

/-- **Newman's covariance inequality** in abstract form: if `L ± F` and `M ± G` are increasing, the
covariance of `F, G` is at most the covariance of `L, M` in absolute value. -/
theorem abs_expJ_cov_le (hJ : ∀ e ∈ E, 0 ≤ J e) {L M F G : ConfigSpace V → ℝ}
    (hF : Monotone fun s => L s + F s) (hF' : Monotone fun s => L s - F s)
    (hG : Monotone fun s => M s + G s) (hG' : Monotone fun s => M s - G s) :
    |expJ E J h (fun s => F s * G s) - expJ E J h F * expJ E J h G| ≤
      expJ E J h (fun s => L s * M s) - expJ E J h L * expJ E J h M := by
  have h1 := expJ_fkg (h := h) hJ hF hG
  have h2 := expJ_fkg (h := h) hJ hF' hG'
  have h3 := expJ_fkg (h := h) hJ hF hG'
  have h4 := expJ_fkg (h := h) hJ hF' hG
  simp only [add_mul, mul_add, sub_mul, mul_sub, InterfaceFreeEnergyUpper.expJ_add,
    InterfaceFreeEnergyUpper.expJ_sub] at h1 h2 h3 h4
  rw [abs_le]
  constructor <;> linarith

lemma abs_expJ_le {F : ConfigSpace V → ℝ} {c : ℝ} (hF : ∀ s, |F s| ≤ c) : |expJ E J h F| ≤ c := by
  have hZ := ZJ_pos E J h
  rw [expJ, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [ZJ, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [abs_mul, abs_of_nonneg (wJ_nonneg E J h s)]
  exact mul_le_mul_of_nonneg_right (hF s) (wJ_nonneg E J h s)

end Finite

variable {d : ℕ}

/-- Box expectations of every continuous observable converge to the free state. -/
theorem tendsto_boxExp_continuous {β : ℝ} (hβ : 0 ≤ β) (f : C(ConfigSpace (Site d), ℝ)) :
    Tendsto (fun n => boxExp d n β f) atTop
      (𝓝 (∫ ω, f ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d))))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (spinProdAlg d) (spinProdAlg_separatesPoints d) f (ε / 3) (by positivity)
  have hpt : ∀ ω, |f ω - (p : C(ConfigSpace (Site d), ℝ)) ω| ≤ ε / 3 := fun ω => by
    rw [abs_sub_comm]
    exact (((p : C(ConfigSpace (Site d), ℝ)) - f).norm_coe_le_norm ω).trans hp.le
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_boxExp hβ p.2)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq] at h1 ⊢
  have h2 : |boxExp d n β f - boxExp d n β (p : C(ConfigSpace (Site d), ℝ))| ≤ ε / 3 := by
    unfold boxExp
    rw [← InterfaceFreeEnergyUpper.expJ_sub]
    exact abs_expJ_le fun s => hpt _
  have h3 : |∫ ω, f ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) -
      ∫ ω, (p : C(ConfigSpace (Site d), ℝ)) ω
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))| ≤ ε / 3 := by
    rw [← integral_sub (integrable_continuousMap _ f) (integrable_continuousMap _ _)]
    have := norm_integral_le_of_norm_le_const (C := ε / 3)
      (μ := (freeState d β 0 : Measure (ConfigSpace (Site d))))
      (f := fun ω => f ω - (p : C(ConfigSpace (Site d), ℝ)) ω) (ae_of_all _ hpt)
    simpa using this
  rw [abs_le] at h2 h3
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma eventually_boxExp_spin (β : ℝ) (x : Site d) :
    ∀ᶠ n in atTop, boxExp d n β (fun ω => spin ω x) = 0 := by
  filter_upwards [eventually_subset_boxFinset {x}] with n hn
  have hx : x ∈ boxFinset d n := hn (mem_singleton_self x)
  have := InterfaceFreeEnergyUpper.expJ_spin_neg_field (graphS d (boxFinset d n)).edgeFinset
    (fun _ => β) 0 ⟨x, hx⟩
  have e : (fun y => -(0 : {v : Site d // v ∈ boxFinset d n} → ℝ) y) = 0 := by ext; simp
  rw [e] at this
  unfold boxExp
  simp only [spin_extendBox _ hx]
  linarith

/-- The spins have mean zero in the free state at zero field. -/
lemma integral_spin_freeState {β : ℝ} (hβ : 0 ≤ β) (x : Site d) :
    ∫ ω, spin ω x ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) = 0 :=
  tendsto_nhds_unique (tendsto_boxExp_continuous hβ ⟨fun ω => spin ω x, continuous_spin_apply x⟩)
    (tendsto_const_nhds.congr' ((eventually_boxExp_spin β x).mono fun _ h => h.symm))

/-- If `F` is Lipschitz in the spins with constants `a`, then `∑ a_x σ_x + F` is increasing. -/
lemma monotone_add_of_lipschitz {A : Finset (Site d)} {a : Site d → ℝ}
    {F : ConfigSpace (Site d) → ℝ}
    (hF : ∀ ω ω', |F ω - F ω'| ≤ ∑ x ∈ A, a x * |spin ω x - spin ω' x|) :
    Monotone fun ω => ∑ x ∈ A, a x * spin ω x + F ω := fun ω ω' hle => by
  have h1 : ∑ x ∈ A, a x * |spin ω x - spin ω' x| =
      ∑ x ∈ A, a x * spin ω' x - ∑ x ∈ A, a x * spin ω x := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hs : spin ω x ≤ spin ω' x := by
      have := Bool.le_iff_imp.mp (hle x)
      cases h : ω x <;> cases h' : ω' x <;> simp_all [spin]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs), mul_sub]
  have h2 := (abs_le.mp (hF ω ω')).2
  rw [h1] at h2
  change _ + _ ≤ _ + _
  linarith

/-- **Newman's covariance inequality for the free state** on `ℤ^d` at zero field: the covariance of
two continuous functions, Lipschitz in the spins with constants `a` on `A` and `b` on `B`, is at
most `⟨(∑_{x ∈ A} a_x σ_x) (∑_{y ∈ B} b_y σ_y)⟩`. -/
theorem freeState_abs_cov_le {β : ℝ} (hβ : 0 ≤ β) {A B : Finset (Site d)} {a b : Site d → ℝ}
    {F G : ConfigSpace (Site d) → ℝ} (hFc : Continuous F) (hGc : Continuous G)
    (hF : ∀ ω ω', |F ω - F ω'| ≤ ∑ x ∈ A, a x * |spin ω x - spin ω' x|)
    (hG : ∀ ω ω', |G ω - G ω'| ≤ ∑ x ∈ B, b x * |spin ω x - spin ω' x|) :
    |∫ ω, F ω * G ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) -
        (∫ ω, F ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) *
          ∫ ω, G ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))| ≤
      ∫ ω, (∑ x ∈ A, a x * spin ω x) * ∑ y ∈ B, b y * spin ω y
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) := by
  have hL : ∀ (A : Finset (Site d)) (a : Site d → ℝ),
      Continuous fun ω : ConfigSpace (Site d) => ∑ x ∈ A, a x * spin ω x := fun A a =>
    continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_spin_apply x)
  have hmean : ∫ ω, ∑ x ∈ A, a x * spin ω x
      ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) = 0 := by
    have hi : ∀ x ∈ A, Integrable (fun ω => a x * spin ω x)
        (freeState d β 0 : Measure (ConfigSpace (Site d))) := fun x _ =>
      integrable_continuousMap _ ⟨_, continuous_const.mul (continuous_spin_apply x)⟩
    rw [integral_finsetSum _ hi]
    exact sum_eq_zero fun x _ => by rw [integral_const_mul, integral_spin_freeState hβ, mul_zero]
  have t : ∀ {K : ConfigSpace (Site d) → ℝ}, Continuous K → Tendsto (fun n => boxExp d n β K) atTop
      (𝓝 (∫ ω, K ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d))))) := fun {K} hK =>
    tendsto_boxExp_continuous hβ ⟨K, hK⟩
  have lhs := ((t (hFc.mul hGc)).sub ((t hFc).mul (t hGc))).abs
  have rhs := (t ((hL A a).mul (hL B b))).sub ((t (hL A a)).mul (t (hL B b)))
  rw [hmean, zero_mul, sub_zero] at rhs
  refine le_of_tendsto_of_tendsto' lhs rhs fun n => ?_
  have hneg : ∀ {A : Finset (Site d)} {a : Site d → ℝ} {F : ConfigSpace (Site d) → ℝ},
      (∀ ω ω', |F ω - F ω'| ≤ ∑ x ∈ A, a x * |spin ω x - spin ω' x|) →
      Monotone fun ω => ∑ x ∈ A, a x * spin ω x - F ω := fun {A a F} hF => by
    simp only [sub_eq_add_neg]
    refine monotone_add_of_lipschitz (F := fun ω => -F ω) fun ω ω' => ?_
    rw [neg_sub_neg, abs_sub_comm]; exact hF ω ω'
  have hext : Monotone (extendBox (d := d) n) := fun s s' hle x => by
    unfold extendBox
    split_ifs with hx
    · exact hle _
    · exact le_rfl
  exact abs_expJ_cov_le (fun _ _ => hβ) ((monotone_add_of_lipschitz hF).comp hext)
    ((hneg hF).comp hext) ((monotone_add_of_lipschitz hG).comp hext) ((hneg hG).comp hext)

end StatMech.Ising.Scaling.Field
