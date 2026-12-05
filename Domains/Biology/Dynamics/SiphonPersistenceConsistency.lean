/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SiphonPersistence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# Persistence forces consistency

For admissible rates, a conservative and persistent reaction network has a consistent
associated Petri net: some vector `v` with all entries positive satisfies `Γ v = 0`.

By the Farkas alternative it suffices that every `y` with `y Γ ≥ 0` has `y Γ = 0`. The
conserved positive vector confines solutions to a box, so the field clamped to that box is
globally Lipschitz and bounded and has a global solution from the all-ones state. That solution
stays nonnegative, since each coordinate of the field is nonnegative where the coordinate
vanishes, and hence stays in the box, where it solves the original equation. Persistence and
compactness of the box keep every rate bounded below by a positive constant at late times. If
`(y Γ)_r > 0` for some reaction `r`, then `y · φ` therefore grows at least linearly, which
contradicts the boundedness of the solution. Unlike the source, the argument uses no
time averages.

## References

* David Angeli, Patrick De Leenheer, and Eduardo D. Sontag,
  *A Petri net approach to the study of persistence in chemical reaction networks*, Mathematical
  Biosciences 210 (2007), 598–618, Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.SiphonPersistenceWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced Filter Topology Set
open scoped NNReal

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- For finitely many reactions (`[Fintype ρ]`), the associated Petri net is consistent: there
is a vector `v` with all entries positive and `Γ v = 0`, that is, `∑_{r : ρ} Γ_{jr} v_r = 0` for
every species `j`. -/
def IsConsistent [Fintype ρ] : Prop :=
  ∃ v : ρ → ℝ, (∀ r, 0 < v r) ∧ ∀ j, ∑ r, stoich N j r * v r = 0

/-- **Consistency characterization.** The associated Petri net is consistent if and only if
some vector with positive entries lies in the right kernel of the stoichiometry matrix. -/
theorem isConsistent_iff [Fintype ρ] :
    IsConsistent N ↔ ∃ v : ρ → ℝ, (∀ r, 0 < v r) ∧ ∀ j, ∑ r, stoich N j r * v r = 0 :=
  Iff.rfl

/-- **Stiemke alternative for the stoichiometry matrix.** If every `y` with `y Γ ≥ 0` has
`y Γ = 0`, the associated Petri net is consistent. -/
theorem isConsistent_of_dual [Fintype S] [Fintype ρ]
    (h : ∀ y : S → ℝ, (∀ r, 0 ≤ ∑ j, y j * stoich N j r) →
      ∀ r, ∑ j, y j * stoich N j r = 0) :
    IsConsistent N := by
  classical
  let eS := Fintype.equivFin S
  let eR := Fintype.equivFin ρ
  let A : Matrix (Fin (Fintype.card S)) (Fin (Fintype.card ρ)) ℝ :=
    fun i k => stoich N (eS.symm i) (eR.symm k)
  let b : Fin (Fintype.card S) → ℝ := fun i => -∑ k, A i k
  have hAt (y' : Fin (Fintype.card S) → ℝ) (r : ρ) :
      (A.transpose.mulVec y') (eR r) = ∑ j, y' (eS j) * stoich N j r := by
    change ∑ i, A i (eR r) * y' i = _
    simp only [A, Equiv.symm_apply_apply]
    rw [← eS.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hdual : ∀ y' : Fin (Fintype.card S) → ℝ, (∀ k, 0 ≤ (A.transpose.mulVec y') k) →
      0 ≤ b ⬝ᵥ y' := by
    intro y' hy'
    have hz : ∀ r, ∑ j, y' (eS j) * stoich N j r = 0 :=
      h (fun j => y' (eS j)) fun r => by rw [← hAt]; exact hy' (eR r)
    have hzero : ∀ k, (A.transpose.mulVec y') k = 0 := by
      intro k
      rw [show k = eR (eR.symm k) by simp, hAt]
      exact hz _
    have hb : b ⬝ᵥ y' = -∑ k, (A.transpose.mulVec y') k := by
      simp only [dotProduct, b, Matrix.mulVec, Matrix.transpose_apply, neg_mul,
        Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hb, Finset.sum_eq_zero fun k _ => hzero k, neg_zero]
  obtain ⟨x, hx, hAx⟩ := (Matrix.exists_nonneg_mulVec_eq_iff A b).mpr hdual
  refine ⟨fun r => 1 + x (eR r), fun r => by linarith [hx (eR r)], fun j => ?_⟩
  have hrow := congrFun hAx (eS j)
  simp only [Matrix.mulVec, dotProduct, A, b, Equiv.symm_apply_apply] at hrow
  rw [← eR.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, mul_add, mul_one, Finset.sum_add_distrib]
  linarith

private theorem rate_nonneg [Fintype S] [DecidableEq S] {R : (S → ℝ) → ρ → ℝ}
    (hR : IsAdmissibleRate N R) {x : S → ℝ} (hx : x ∈ Ici 0) (r : ρ) : 0 ≤ R x r := by
  by_cases h : ∀ j, 0 < N.src r j → 0 < x j
  · exact (hR.pos_of_reactants_pos r x hx h).le
  · push Not at h
    obtain ⟨j, hj, hxj⟩ := h
    exact (hR.zero_of_reactant_zero r x hx ⟨j, hj, le_antisymm hxj (hx j)⟩).ge

private theorem field_nonneg_of_eq_zero [Fintype S] [DecidableEq S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} (hR : IsAdmissibleRate N R) {x : S → ℝ} (hx : x ∈ Ici 0) {j : S}
    (hxj : x j = 0) : 0 ≤ field N R x j := by
  rw [field_apply]
  refine Finset.sum_nonneg fun r _ => ?_
  by_cases h : 0 < N.src r j
  · rw [hR.zero_of_reactant_zero r x hx ⟨j, h, hxj⟩, mul_zero]
  · have h0 : N.src r j = 0 := Nat.eq_zero_of_not_pos h
    exact mul_nonneg (by simp [stoich, h0]) (rate_nonneg N hR hx r)

private theorem sum_mul_field [Fintype S] [Fintype ρ] (R : (S → ℝ) → ρ → ℝ) (y x : S → ℝ) :
    ∑ j, y j * field N R x j = ∑ r, (∑ j, y j * stoich N j r) * R x r := by
  calc
    ∑ j, y j * field N R x j = ∑ j, ∑ r, (y j * stoich N j r) * R x r := by
      simp only [field, Finset.mul_sum, mul_assoc]
    _ = ∑ r, ∑ j, (y j * stoich N j r) * R x r := Finset.sum_comm
    _ = ∑ r, (∑ j, y j * stoich N j r) * R x r := by simp [Finset.sum_mul]

/-- The coordinatewise projection onto the box `[0, b]`. -/
private def clamp (b x : S → ℝ) : S → ℝ := fun j => max 0 (min (x j) (b j))

private theorem clamp_mem {b : S → ℝ} (hb : 0 ≤ b) (x : S → ℝ) : clamp b x ∈ Icc 0 b :=
  ⟨fun _ => le_max_left _ _, fun j => max_le (hb j) (min_le_right _ _)⟩

private theorem clamp_of_mem {b x : S → ℝ} (hx : x ∈ Icc 0 b) : clamp b x = x :=
  funext fun j => by simp only [clamp]; rw [min_eq_left (hx.2 j)]; exact max_eq_right (hx.1 j)

private theorem clamp_eq_zero {b x : S → ℝ} {j : S} (hxj : x j ≤ 0) : clamp b x j = 0 :=
  max_eq_left ((min_le_left _ _).trans hxj)

private theorem lipschitzWith_clamp [Fintype S] (b : S → ℝ) : LipschitzWith 1 (clamp b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
  calc
    dist (clamp b x j) (clamp b y j) ≤ |min (x j) (b j) - min (y j) (b j)| := by
      simp only [clamp, Real.dist_eq]
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    _ ≤ max |x j - y j| |b j - b j| := abs_min_sub_min_le_max _ _ _ _
    _ = dist (x j) (y j) := by simp [Real.dist_eq]
    _ ≤ dist x y := dist_le_pi_dist x y j

private theorem global_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {K L : ℝ≥0} (hF : LipschitzWith K F) (hL : ∀ p, ‖F p‖ ≤ L)
    (p : E) : ∃ f : ℝ → E, f 0 = p ∧ ∀ t, HasDerivAt f (F (f t)) t := by
  have hlocal (n : ℕ) : ∃ f : ℝ → E, f 0 = p ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), HasDerivAt f (F (f t)) t := by
    let t₀ : Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := ⟨0, by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      constructor <;> linarith⟩
    have hpl : IsPicardLindelof (fun _ => F) t₀ p (L * ((n : ℝ≥0) + 1)) 0 L K := by
      constructor
      · exact fun _ _ => hF.lipschitzOnWith
      · exact fun _ _ => continuousOn_const
      · exact fun _ _ q _ => hL q
      · simp [t₀]
    obtain ⟨f, hf0, hf⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨f, hf0, fun t ht => (hf t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  choose g hg0 hg using hlocal
  have compat (n m : ℕ) (t : ℝ)
      (hn : t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1))
      (hm : t ∈ Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1)) : g n t = g m t := by
    let r := min ((n : ℝ) + 1) ((m : ℝ) + 1)
    have hr : 0 < r := by dsimp [r]; positivity
    have hn' : Ioo (-r) r ⊆ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      intro s hs
      have := min_le_left ((n : ℝ) + 1) ((m : ℝ) + 1)
      constructor <;> dsimp [r] at * <;> linarith [hs.1, hs.2]
    have hm' : Ioo (-r) r ⊆ Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
      intro s hs
      have := min_le_right ((n : ℝ) + 1) ((m : ℝ) + 1)
      constructor <;> dsimp [r] at * <;> linarith [hs.1, hs.2]
    have hu := ODE_solution_unique_of_mem_Ioo (v := fun _ => F)
      (s := fun _ => univ) (fun _ _ => hF.lipschitzOnWith)
      (show (0 : ℝ) ∈ Ioo (-r) r by constructor <;> linarith)
      (fun s hs => ⟨hg n s (hn' hs), mem_univ _⟩)
      (fun s hs => ⟨hg m s (hm' hs), mem_univ _⟩) ((hg0 n).trans (hg0 m).symm)
    apply hu
    change -min ((n : ℝ) + 1) ((m : ℝ) + 1) < t ∧
      t < min ((n : ℝ) + 1) ((m : ℝ) + 1)
    rw [neg_lt, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith [hn.1], by linarith [hm.1]⟩, hn.2, hm.2⟩
  have hn (t : ℝ) : ∃ n : ℕ, t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    refine ⟨n, ?_⟩
    have := (abs_lt.mp hn)
    constructor <;> linarith [this.1, this.2]
  choose idx hidx using hn
  let f := fun t => g (idx t) t
  refine ⟨f, hg0 (idx 0), ?_⟩
  intro t
  let n := idx t
  have hn := hidx t
  have he : f =ᶠ[𝓝 t] g n := by
    filter_upwards [Ioo_mem_nhds hn.1 hn.2] with s hs
    exact compat (idx s) n s (hidx s) hs
  have hd := (hg n t hn).congr_of_eventuallyEq he
  have heq : f t = g n t := compat (idx t) n t (hidx t) hn
  simpa only [heq] using hd

/-- If a real function starts positive and has nonnegative derivative wherever it is
nonpositive, it stays nonnegative at all nonnegative times. -/
private theorem nonneg_of_deriv_nonneg_of_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : 0 < f 0) (hd : ∀ t, f t ≤ 0 → 0 ≤ f' t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have key (ε : ℝ) (hε : 0 < ε) : -f t ≤ ε * (1 + t) := by
    have hB (s : ℝ) : HasDerivAt (fun u => ε * (1 + u)) ε s := by
      simpa using ((hasDerivAt_id s).const_add 1).const_mul ε
    refine image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -f s)
      (f' := fun s => -f' s) (a := 0) (b := t) (B := fun u => ε * (1 + u)) (B' := fun _ => ε)
      (fun s _ => (hf s).neg.continuousAt.continuousWithinAt)
      (fun s _ => (hf s).neg.hasDerivWithinAt) (by simp; linarith) hB ?_ ⟨ht, le_rfl⟩
    intro s hs hfs
    have hneg : f s ≤ 0 := by
      have : 0 < ε * (1 + s) := mul_pos hε (by linarith [hs.1])
      linarith
    have := hd s hneg
    linarith
  by_contra hneg
  push Not at hneg
  have h := key (-f t / (2 * (1 + t))) (div_pos (by linarith) (by linarith))
  have h2 : -f t / (2 * (1 + t)) * (1 + t) = -f t / 2 := by
    field_simp
  rw [h2] at h
  linarith

/-- **Necessary condition for persistence** (Angeli–De Leenheer–Sontag 2007, Theorem 1). For
admissible rates `R`, a conservative and persistent network has a consistent associated Petri
net.

Source: D. Angeli, P. De Leenheer, E. D. Sontag, Math. Biosci. 210 (2007) 598–618,
Theorem 1. -/
theorem isConsistent_of_isPersistent [Fintype S] [DecidableEq S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} (hR : IsAdmissibleRate N R) (hcons : IsConservative N)
    (hpers : IsPersistent N R) :
    IsConsistent N := by
  apply isConsistent_of_dual N
  intro y hy
  by_contra hne
  push Not at hne
  obtain ⟨r₀, hr₀⟩ := hne
  set γ := ∑ j, y j * stoich N j r₀ with hγdef
  have hγ : 0 < γ := lt_of_le_of_ne (hy r₀) (Ne.symm hr₀)
  -- The box `[0, b]` cut out by the positive conserved vector `c`.
  obtain ⟨c, hc, hcΓ⟩ := hcons
  let x₀ : S → ℝ := fun _ => 1
  let Q := ∑ k, c k * x₀ k
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun k _ => by simp [x₀, (hc k).le]
  let b : S → ℝ := fun i => Q / c i
  have hb : 0 ≤ b := fun i => div_nonneg hQ (hc i).le
  have hboxU : Icc (0 : S → ℝ) b ⊆ Ici 0 := fun x hx => hx.1
  -- The field is `C¹` near the orthant, hence Lipschitz and bounded on the box.
  obtain ⟨U, hUo, hU, hA⟩ := hR.analytic
  have hfU : ContDiffOn ℝ 1 (field N R) U := by
    refine contDiffOn_pi.2 fun j => ?_
    simp only [field]
    exact ContDiffOn.sum fun r _ =>
      contDiffOn_const.mul ((hA r).contDiffOn hUo.uniqueDiffOn)
  obtain ⟨K, hK⟩ := (hfU.mono (hboxU.trans hU)).exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 b) isCompact_Icc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hfU.continuousOn.mono (hboxU.trans hU))
  -- The field clamped to the box is globally Lipschitz and bounded.
  let G : (S → ℝ) → S → ℝ := fun x => field N R (clamp b x)
  have hG : LipschitzWith (K * 1) G := by
    have := hK.comp (lipschitzWith_clamp b).lipschitzOnWith (s := univ)
      (fun x _ => clamp_mem hb x)
    exact lipschitzOnWith_univ.mp this
  let L : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hGL (p : S → ℝ) : ‖G p‖ ≤ L := (hM _ (clamp_mem hb p)).trans (le_max_left M 0)
  obtain ⟨φ, hφ0, hφ⟩ := global_solution hG hGL x₀
  have hφj (t : ℝ) (j : S) : HasDerivAt (fun s => φ s j) (G (φ t) j) t :=
    hasDerivAt_pi.1 (hφ t) j
  -- The solution stays nonnegative.
  have hnonneg (t : ℝ) (ht : 0 ≤ t) (j : S) : 0 ≤ φ t j := by
    refine nonneg_of_deriv_nonneg_of_nonpos (f := fun s => φ s j) (fun s => hφj s j)
      (by simp [hφ0, x₀]) (fun s hs => ?_) ht
    exact field_nonneg_of_eq_zero N hR (clamp_mem hb (φ s)).1 (clamp_eq_zero hs)
  -- The conserved quantity `c · φ` is constant.
  have hconsv (t : ℝ) : ∑ j, c j * φ t j = Q := by
    have hd (s : ℝ) : HasDerivAt (fun u => ∑ j, c j * φ u j) 0 s := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hφj s j).const_mul (c j)
      convert h using 1
      rw [sum_mul_field N R c (clamp b (φ s))]
      simp [hcΓ]
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa [hφ0] using this
  have hbox (t : ℝ) (ht : 0 ≤ t) : φ t ∈ Icc (0 : S → ℝ) b := by
    refine ⟨fun j => hnonneg t ht j, fun i => (le_div_iff₀ (hc i)).mpr ?_⟩
    rw [mul_comm, ← hconsv t]
    exact Finset.single_le_sum (fun k _ => mul_nonneg (hc k).le (hnonneg t ht k))
      (Finset.mem_univ i)
  have hGeq (t : ℝ) (ht : 0 ≤ t) : G (φ t) = field N R (φ t) := by
    simp only [G, clamp_of_mem (hbox t ht)]
  have hsol : IsSolution N R x₀ φ := by
    refine ⟨hφ0, fun t ht => ⟨fun j => hnonneg t ht j, ?_⟩⟩
    rw [← hGeq t ht]
    exact (hφ t).hasDerivWithinAt
  -- Persistence keeps the rate of `r₀` bounded below at late times.
  have hlow : ∃ m > 0, ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀, m ≤ R (φ t) r₀ := by
    by_contra hlow
    push Not at hlow
    have hseq (n : ℕ) : ∃ t, (n : ℝ) ≤ t ∧ R (φ t) r₀ < 1 / ((n : ℝ) + 1) :=
      hlow _ (by positivity) n (Nat.cast_nonneg n)
    choose τ hτ hτR using hseq
    have hmem (n : ℕ) : φ (τ n) ∈ Icc (0 : S → ℝ) b :=
      hbox _ ((Nat.cast_nonneg n).trans (hτ n))
    obtain ⟨z, hz, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    have htt : Tendsto (τ ∘ ψ) atTop atTop :=
      tendsto_atTop_mono (fun n => (Nat.cast_le.2 (hψ.id_le n)).trans (hτ (ψ n)))
        tendsto_natCast_atTop_atTop
    have hcl : MapClusterPt z atTop φ := MapClusterPt.of_comp htt hlim.mapClusterPt
    have hzpos := hpers x₀ (fun _ => one_pos) φ hsol z hcl
    have hRz : 0 < R z r₀ := hR.pos_of_reactants_pos r₀ z hz.1 fun j _ => hzpos j
    have hcont : Tendsto (fun n => R (φ (τ (ψ n))) r₀) atTop (𝓝 (R z r₀)) :=
      ((hA r₀ z (hU hz.1)).continuousAt.tendsto).comp hlim
    have hsmall : Tendsto (fun n => 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ.tendsto_atTop
    obtain ⟨n, hn1, hn2⟩ := ((hcont.eventually (lt_mem_nhds (half_lt_self hRz))).and
      (hsmall.eventually (gt_mem_nhds (half_pos hRz)))).exists
    have := hτR (ψ n)
    linarith
  obtain ⟨m, hm, T₀, hT₀, hlate⟩ := hlow
  -- Hence `y · φ` grows at least linearly, which contradicts boundedness.
  let g : ℝ → ℝ := fun t => ∑ j, y j * φ t j
  have hg (t : ℝ) : HasDerivAt g (∑ j, y j * G (φ t) j) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hφj t j).const_mul (y j)
  have hgrow (t : ℝ) (ht : T₀ ≤ t) : γ * m ≤ ∑ j, y j * G (φ t) j := by
    have ht0 : 0 ≤ t := hT₀.trans ht
    rw [hGeq t ht0, sum_mul_field N R y (φ t)]
    calc
      γ * m ≤ γ * R (φ t) r₀ := mul_le_mul_of_nonneg_left (hlate t ht) hγ.le
      _ ≤ ∑ r, (∑ j, y j * stoich N j r) * R (φ t) r :=
        Finset.single_le_sum (f := fun r => (∑ j, y j * stoich N j r) * R (φ t) r)
          (fun r _ => mul_nonneg (hy r) (rate_nonneg N hR (hbox t ht0).1 r))
          (Finset.mem_univ r₀)
  have hlin : ∀ t ∈ Ici T₀, γ * m * (t - T₀) ≤ g t - g T₀ := by
    intro t ht
    refine (convex_Ici T₀).mul_sub_le_image_sub_of_le_deriv
      (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => (hg s).differentiableAt.differentiableWithinAt) ?_ T₀ le_rfl t ht ht
    intro s hs
    rw [interior_Ici] at hs
    rw [(hg s).deriv]
    exact hgrow s (le_of_lt hs)
  let B := ∑ j, |y j| * b j
  have hgB (t : ℝ) (ht : 0 ≤ t) : g t ≤ B := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := le_abs_self (y j * φ t j)
    rw [abs_mul, abs_of_nonneg (hnonneg t ht j)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((hbox t ht).2 j) (abs_nonneg _))
  have hγm : 0 < γ * m := mul_pos hγ hm
  let t := T₀ + (|B - g T₀| + 1) / (γ * m)
  have htT : T₀ ≤ t := le_add_of_nonneg_right (by positivity)
  have h1 := hlin t htT
  have h2 : γ * m * (t - T₀) = |B - g T₀| + 1 := by
    simp only [t, add_sub_cancel_left]
    field_simp
  have h3 := hgB t (hT₀.trans htT)
  have h4 := le_abs_self (B - g T₀)
  linarith

end WantedExt.Biology.Biophysics.SiphonPersistenceWanted
