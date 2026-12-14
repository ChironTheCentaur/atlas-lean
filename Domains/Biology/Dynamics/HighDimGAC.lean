/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.LowDimMultiLinkageGAC
public import Domains.Biology.Dynamics.StronglyEndotacticPersistence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Global Attractor Conjecture in arbitrary and high stoichiometric dimension (`d ≥ 4`)

This file extends the Global Attractor Conjecture beyond single linkage classes (Anderson 2011)
and stoichiometric dimension at most three (Pantea 2012, `LowDimMultiLinkageGAC`) to arbitrary
stoichiometric dimension `d ≥ 1` (in particular multi-linkage networks in `d ≥ 4`), via two
complementary results:

1. **Gopalkrishnan–Miller–Shiu (2014), Theorem 1.2 (strongly endotactic networks in any
   dimension).** Bridging `ReactionNetwork` to `RealExponentNetwork` (`toRealExponent`) lets
   `StronglyEndotacticPersistence.isPermanent_of_isStronglyEndotactic` yield uniform persistence
   for every strongly endotactic mass-action system in arbitrary dimension `d` (even without
   complex balance), and hence the Global Attractor Conjecture for every strongly endotactic
   complex-balanced system (`globalAttractor_of_isStronglyEndotactic`).
2. **Projected face repulsion (`FaceRepulsive`) and high-dimensional multi-linkage GAC (`d ≥ 4`).**
   Near any coordinate face `{x_W = 0}` where the species outside `W` stay in a compact positive
   box `[m, M]`, the restricted coordinates `x|_W` satisfy the tempered mass-action differential
   inclusion of the projected real-exponent network `restrictSpecies N W`. Whenever
   `restrictSpecies N W` is strongly endotactic (for instance, whenever the projected network on
   `W` has a single linkage class, even when `N` itself has multiple linkage classes and is NOT
   globally strongly endotactic), the exterior log-drift negativity of Gopalkrishnan–Miller–Shiu
   makes the face entropy barrier `∑_{s ∈ W} (x_s - x_s log x_s)` nondecreasing near `{x_W = 0}`,
   proving `FaceRepulsive N k W` in arbitrary dimension. Combining this with the dimension-free
   facet, interior-cone, and codimension-two boundary-edge repulsion of `LowDimMultiLinkageGAC`
   yields a unified Global Attractor Theorem in arbitrary dimension `d`
   (`globalAttractor_of_highDim_faceCriterion`) and its sharp `d ≤ 4` specialization
   (`globalAttractor_of_finrank_le_four`), strictly subsuming Anderson (2011), Pantea (2012), and
   Gopalkrishnan–Miller–Shiu (2014).

## Main results

* `persistent_of_isStronglyEndotactic`: every forward positive mass-action trajectory of a
  strongly endotactic `ReactionNetwork` is uniformly persistent in any dimension.
* `globalAttractor_of_isStronglyEndotactic`: **Gopalkrishnan–Miller–Shiu (2014), Theorem 1.2** —
  the Global Attractor Conjecture for strongly endotactic complex-balanced systems in arbitrary
  dimension `d`.
* `FaceRepulsive`: generalized ε-η transverse face repulsion strictly weakening
  `LowDimMultiLinkageGAC.TransverseRepulsive`.
* `faceRepulsive_of_isStronglyEndotactic_restrict`: every coordinate face `W` whose projected
  network `restrictSpecies N W` is strongly endotactic is `FaceRepulsive`, in any dimension.
* `faceRepulsive_of_hasOneLinkageClass_restrict`: for a weakly reversible network, every face
  `W` whose projected network has one linkage class is `FaceRepulsive`.
* `globalAttractor_of_highDim_faceCriterion`: arbitrary-dimension (`d ≥ 4`) multi-linkage Global
  Attractor Theorem whenever every non-vertex face of codimension `≥ 3` has either an interior
  transverse cone or a strongly endotactic projection.
* `globalAttractor_of_finrank_le_four`: `d ≤ 4` multi-linkage Global Attractor Theorem requiring
  the criterion only on codimension-three faces (`finrank (S|_W) = 3`).
* `persistent_of_bounded_of_highDim_faceCriterion`: persistence without complex balance for
  bounded trajectories of weakly reversible networks in arbitrary dimension `d`.

## References

* M. Gopalkrishnan, E. Miller, and A. Shiu, *A geometric approach to the global attractor
  conjecture*, SIAM J. Appl. Dyn. Syst. 13 (2014), 758–797 (arXiv:1305.5303), Theorems 1.1–1.3.
* C. Pantea, *On the persistence and global stability of mass-action systems*, SIAM J. Math.
  Anal. 44 (2012), 1636–1673.
* D. F. Anderson, *A proof of the global attractor conjecture in the single linkage class case*,
  SIAM J. Appl. Math. 71 (2011), 1487–1508.
-/

@[expose] public section

open MathlibExt.Biology.Dynamics
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork
open WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted
open Domains.Biology.Dynamics.AndersonSingleLinkageGAC
open Domains.Biology.Dynamics.LowDimMultiLinkageGAC
open Finset Set Filter
open scoped Topology

namespace Domains.Biology.Dynamics.HighDimGAC

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-! ### Section 1: Bridging `ReactionNetwork` and `RealExponentNetwork` -/

/-- View a natural-exponent `ReactionNetwork` as a `RealExponentNetwork` by casting exponents
`ℕ → ℝ`. -/
def toRealExponent (N : ReactionNetwork S ρ) : RealExponentNetwork S ρ where
  src r s := (N.src r s : ℝ)
  prod r s := (N.prod r s : ℝ)

/-- Restrict a `ReactionNetwork` to the species subset `W` as a `RealExponentNetwork` on `W`. -/
def restrictSpecies (N : ReactionNetwork S ρ) (W : Finset S) : RealExponentNetwork W ρ where
  src r s := (N.src r s.1 : ℝ)
  prod r s := (N.prod r s.1 : ℝ)

omit [Fintype S] [Fintype ρ] in
/-- The stoichiometric subspace is unchanged by casting to a `RealExponentNetwork`. -/
theorem toRealExponent_stoichiometricSubspace (N : ReactionNetwork S ρ) :
    (toRealExponent N).stoichiometricSubspace = N.stoichiometricSubspace := by
  rfl

/-- The mass-action vector field of `toRealExponent N` agrees with `N.massActionField`. -/
theorem toRealExponent_massActionField (N : ReactionNetwork S ρ) (k : ρ → ℝ) (x : S → ℝ) :
    (toRealExponent N).massActionField k x = N.massActionField k x := by
  funext s
  simp only [RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector,
    ReactionNetwork.massActionField, toRealExponent, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, Real.rpow_natCast]

omit [Fintype S] [Fintype ρ] in
/-- The stoichiometric subspace of `restrictSpecies N W` is the restriction of
`N.stoichiometricSubspace` to `W`. -/
theorem restrictSpecies_stoichiometricSubspace (N : ReactionNetwork S ρ) (W : Finset S) :
    (restrictSpecies N W).stoichiometricSubspace =
      N.stoichiometricSubspace.map (restrictTo W) := by
  simp only [RealExponentNetwork.stoichiometricSubspace, ReactionNetwork.stoichiometricSubspace,
    Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor <;> rintro ⟨r, rfl⟩ <;> exact ⟨r, by funext s; rfl⟩

/-- Restricting the mass-action field of `N` to `W` equals the mass-action field of
`restrictSpecies N W` with rate constants modulated by the species outside `W`. -/
theorem restrictSpecies_massActionField [DecidableEq S] (N : ReactionNetwork S ρ)
    (W : Finset S) (k : ρ → ℝ) (x : S → ℝ) :
    restrictTo W (N.massActionField k x) =
      (restrictSpecies N W).massActionField
        (fun r => k r * ∏ s ∈ Wᶜ, x s ^ N.src r s) (restrictTo W x) := by
  funext s
  simp only [restrictTo, LinearMap.funLeft_apply, ReactionNetwork.massActionField,
    RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector, restrictSpecies,
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Real.rpow_natCast]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hprod : ∏ s' : S, x s' ^ N.src r s' =
      (∏ s' ∈ Wᶜ, x s' ^ N.src r s') * ∏ s' : W, x s'.1 ^ N.src r s'.1 := by
    rw [Finset.prod_coe_sort W (fun s' => x s' ^ N.src r s'), Finset.prod_compl_mul_prod]
  rw [hprod]
  ring

omit [Fintype S] [Fintype ρ] in
/-- Weak reversibility of `N` descends to the projected network `restrictSpecies N W`. -/
theorem restrictSpecies_isWeaklyReversible (N : ReactionNetwork S ρ) (W : Finset S)
    (hwr : N.IsWeaklyReversible) : (restrictSpecies N W).IsWeaklyReversible := by
  intro r
  have hlift : ∀ {u v : S → ℕ}, Relation.ReflTransGen N.Reacts u v →
      Relation.ReflTransGen (restrictSpecies N W).Reacts
        (fun s : W => (u s.1 : ℝ)) (fun s : W => (v s.1 : ℝ)) := by
    intro u v hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨r', rfl, rfl⟩
      exact Relation.ReflTransGen.tail ih ⟨r', rfl, rfl⟩
  exact hlift (hwr r)

omit [Fintype S] [Fintype ρ] in
/-- Weak reversibility of `N` descends to `toRealExponent N`. -/
theorem toRealExponent_isWeaklyReversible (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) : (toRealExponent N).IsWeaklyReversible := by
  intro r
  have hlift : ∀ {u v : S → ℕ}, Relation.ReflTransGen N.Reacts u v →
      Relation.ReflTransGen (toRealExponent N).Reacts
        (fun s : S => (u s : ℝ)) (fun s : S => (v s : ℝ)) := by
    intro u v hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨r', rfl, rfl⟩
      exact Relation.ReflTransGen.tail ih ⟨r', rfl, rfl⟩
  exact hlift (hwr r)

/-- Every global forward positive trajectory of `N` is a trajectory of `toRealExponent N` with
constant tempering `[k, k]`. -/
theorem toRealExponent_isTrajectory (N : ReactionNetwork S ρ) {k : ρ → ℝ}
    (hk : ∀ r, 0 ≤ k r) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) :
    IsTrajectory (toRealExponent N) k k (x 0) (Set.Ici 0) 0 x := by
  have hpos := pos_of_pos_zero N hk hx hx0
  refine ⟨le_rfl, le_rfl, Set.ordConnected_Ici, fun _ ht => ht, fun t ht => ?_⟩
  refine ⟨N.massActionField k (x t), ?_, (hx t ht).hasDerivWithinAt⟩
  refine ⟨hpos t ht, ?_, k, fun _ => ⟨le_rfl, le_rfl⟩, (toRealExponent_massActionField N k _).symm⟩
  rw [toRealExponent_stoichiometricSubspace]
  exact sub_mem_of_solution N k hx ht

/-! ### Section 2: Gopalkrishnan–Miller–Shiu (2014), Theorem 1.2 (any dimension `d`) -/

/-- **Persistence of strongly endotactic mass-action systems (any dimension, no complex balance).**
If `toRealExponent N` is strongly endotactic and `k > 0`, every global forward trajectory starting
in the positive orthant stays uniformly away from the boundary of the orthant. -/
theorem persistent_of_isStronglyEndotactic (N : ReactionNetwork S ρ)
    (hse : IsStronglyEndotactic (toRealExponent N)) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s := by
  have hperm := isPermanent_of_isStronglyEndotactic (toRealExponent N) hse
  obtain ⟨hpers, _⟩ := hperm k k (fun r => ⟨hk r, le_rfl⟩) (x 0) hx0
  have htraj := toRealExponent_isTrajectory N (fun r => (hk r).le) hx hx0
  obtain ⟨K, hKcomp, hKpos, hKsub⟩ := hpers (Set.Ici 0) 0 x htraj
  have hKne : K.Nonempty := ⟨x 0, hKsub ⟨0, le_rfl, rfl⟩⟩
  have hmin : ∀ s, ∃ z ∈ K, IsMinOn (fun y : S → ℝ => y s) K z := fun s =>
    hKcomp.exists_isMinOn hKne (continuous_apply s).continuousOn
  choose zmin hzminK hzmin using hmin
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_forall (fun s => zmin s s) fun s => hKpos _ (hzminK s) s
  exact ⟨δ, hδ, fun t ht s => (hδle s).trans (hzmin s (hKsub ⟨t, ht, rfl⟩))⟩

/-- **Global Attractor Conjecture for strongly endotactic networks** (Gopalkrishnan–Miller–Shiu
2014, Theorem 1.2), convergence form, in arbitrary stoichiometric dimension `d` and with any
number of linkage classes. -/
theorem tendsto_equilibrium_of_isStronglyEndotactic (N : ReactionNetwork S ρ)
    (hse : IsStronglyEndotactic (toRealExponent N)) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {ceq : S → ℝ} (hceq : ∀ s, 0 < ceq s)
    (hclass : ceq - x 0 ∈ N.stoichiometricSubspace) (heq : N.massActionField k ceq = 0) :
    Tendsto x atTop (𝓝 ceq) :=
  tendsto_equilibrium_of_persistent N hk hcstar hcb hx hx0
    (persistent_of_isStronglyEndotactic N hse hk hx hx0) hceq hclass heq

/-- **Global Attractor Conjecture for strongly endotactic networks** (Gopalkrishnan–Miller–Shiu
2014, Theorem 1.2): existence, uniqueness, and global attraction in every positive stoichiometric
compatibility class, in arbitrary dimension `d` and with any number of linkage classes. -/
theorem globalAttractor_of_isStronglyEndotactic (N : ReactionNetwork S ρ)
    (hse : IsStronglyEndotactic (toRealExponent N)) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! ceq : S → ℝ, (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k ceq = 0 ∧ N.IsComplexBalanced k ceq ∧
      ∀ x : ℝ → S → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) →
        Tendsto x atTop (𝓝 ceq) := by
  obtain ⟨ceq, ⟨hceq, hclass, heq⟩, huniq⟩ :=
    N.existsUnique_equilibrium_of_isComplexBalanced hk hcstar hcb hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq,
    N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hceq heq,
    fun x hx0 hx => tendsto_equilibrium_of_isStronglyEndotactic N hse hk hcstar hcb hx
      (hx0 ▸ hx₀) hceq (hx0 ▸ hclass) heq⟩,
    fun y ⟨hy, hyClass, hyEq, _, _⟩ => huniq y ⟨hy, hyClass, hyEq⟩⟩

/-! ### Section 3: Generalized face repulsion (`FaceRepulsive`) and strongly endotactic faces -/

/-- **Generalized transverse face repulsion from `{x_W = 0}`.** In every stoichiometric
compatibility class `p + S` with `p = 0` on `W`, and for all positive levels `0 < m ≤ M`, there is
a collar width `δ > 0` such that along any positive solution on `[a, b]` in the class staying in
`{x_{Wᶜ} ∈ (m, M], ∑_{s ∈ W} x_s < δ}` on `(a, b)`, making `∑_{s ∈ W} x_b s` sufficiently small
(` < η`) forces `∑_{s ∈ W} x_a s < ε`.

This strictly generalizes `LowDimMultiLinkageGAC.TransverseRepulsive` (which corresponds to linear
control `η = τ * ε`) and accommodates nonlinear entropy barriers `∑_{s ∈ W} (x_s - x_s log x_s)`
from strongly endotactic face projections in arbitrary dimension. -/
def FaceRepulsive (N : ReactionNetwork S ρ) (k : ρ → ℝ) (W : Finset S) : Prop :=
  ∀ p : S → ℝ, (∀ s ∈ W, p s = 0) → ∀ m M : ℝ, 0 < m → m ≤ M →
    ∃ δ > 0, ∀ ε > 0, ∃ η > 0, ∀ (x : ℝ → S → ℝ) (a b : ℝ), a ≤ b →
      (∀ t ∈ Icc a b, HasDerivAt x (N.massActionField k (x t)) t) →
      (∀ t ∈ Icc a b, x t - p ∈ N.stoichiometricSubspace) →
      (∀ t ∈ Icc a b, ∀ s, 0 < x t s) →
      (∀ t ∈ Ioo a b, (∀ s ∉ W, m < x t s ∧ x t s ≤ M) ∧ ∑ s ∈ W, x t s < δ) →
      ∑ s ∈ W, x b s < η → ∑ s ∈ W, x a s < ε

/-- Linear `TransverseRepulsive` implies `FaceRepulsive`. -/
theorem faceRepulsive_of_transverseRepulsive {N : ReactionNetwork S ρ} {k : ρ → ℝ}
    {W : Finset S} (h : TransverseRepulsive N k W) : FaceRepulsive N k W := by
  intro p hp m M hm hmM
  obtain ⟨δ, hδ, τ, hτ, hrep⟩ := h p hp m M hm hmM
  refine ⟨δ, hδ, fun ε hε => ⟨τ * ε, mul_pos hτ hε, fun x a b hab hx hV hpos hA hxb => ?_⟩⟩
  have hle := hrep x a b hab hx hV hpos hA
  exact lt_of_mul_lt_mul_left (hle.trans_lt hxb) hτ.le

/-- The scalar face-entropy barrier `u ↦ u - u log u`. -/
private noncomputable def negPhi (u : ℝ) : ℝ := u - u * Real.log u

private theorem hasDerivAt_negPhi {u : ℝ} (hu : 0 < u) :
    HasDerivAt negPhi (-Real.log u) u := by
  have h := (hasDerivAt_id u).fun_sub (Real.hasDerivAt_mul_log hu.ne')
  convert h using 1
  · funext x; rfl
  · ring

private theorem continuous_negPhi : Continuous negPhi :=
  continuous_id.sub Real.continuous_mul_log

private theorem negPhi_zero : negPhi 0 = 0 := by
  simp [negPhi]

private theorem le_negPhi_of_pos_of_le_one {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    u ≤ negPhi u := by
  have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  have hmul : u * Real.log u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le hlog
  simp only [negPhi]
  linarith

private theorem monotoneOn_negPhi : MonotoneOn negPhi (Ioc 0 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      continuous_negPhi.continuousOn
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hasDerivAt_negPhi (ha.1.trans hu.1)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hasDerivAt_negPhi (ha.1.trans hu.1)).deriv]
        exact neg_nonneg.mpr (Real.log_nonpos (ha.1.trans hu.1).le (hu.2.le.trans hb.2)))
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le

/-- **Strongly endotactic projected faces are repulsive in arbitrary dimension.** If the projected
network `restrictSpecies N W` on the species subset `W` is strongly endotactic and `k > 0`, then
the coordinate face `{x_W = 0}` is `FaceRepulsive`, regardless of `dim(S)` or `dim(S|_W)`. -/
theorem faceRepulsive_of_isStronglyEndotactic_restrict (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {W : Finset S}
    (hse : IsStronglyEndotactic (restrictSpecies N W)) :
    FaceRepulsive N k W := by
  classical
  intro p hp m M hm hmM
  rcases W.eq_empty_or_nonempty with rfl | ⟨s₁, hs₁⟩
  · exact ⟨1, one_pos, fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ => by simpa using hε⟩⟩
  by_cases hz : ∃ z₀ : S → ℝ, (∀ s, 0 < z₀ s) ∧ z₀ - p ∈ N.stoichiometricSubspace
  swap
  · refine ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun x a b hab _ hV hpos _ _ => ?_⟩⟩
    exact absurd ⟨x a, hpos a ⟨le_rfl, hab⟩, hV a ⟨le_rfl, hab⟩⟩ hz
  obtain ⟨z₀, hz₀pos, hz₀V⟩ := hz
  let x₀W : W → ℝ := restrictTo W z₀
  have hx₀W : ∀ s : W, 0 < x₀W s := fun s => hz₀pos s.1
  let lo : ρ → ℝ := fun r => k r * ∏ s ∈ Wᶜ, m ^ N.src r s
  let hi : ρ → ℝ := fun r => k r * ∏ s ∈ Wᶜ, M ^ N.src r s
  have hlo : ∀ r, 0 < lo r ∧ lo r ≤ hi r := fun r => by
    refine ⟨mul_pos (hk r) (Finset.prod_pos fun s _ => pow_pos hm _),
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun s _ => pow_nonneg hm.le _)
        fun s _ => pow_le_pow_left₀ hm.le hmM _) (hk r).le⟩
  obtain ⟨R₀, hR₀, hneg⟩ := exists_log_dot_neg_of_abs_log_ge hse hlo hx₀W
  let δ : ℝ := min (Real.exp (-R₀)) (1 / 2)
  have hδ : 0 < δ := lt_min (Real.exp_pos _) one_half_pos
  have hδ_exp : δ ≤ Real.exp (-R₀) := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  have hWcard : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₁, hs₁⟩)
  have htend0 : Tendsto (fun u : ℝ => (W.card : ℝ) * negPhi u) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => (W.card : ℝ) * negPhi u) :=
      continuous_const.mul continuous_negPhi
    simpa [negPhi_zero] using (hc.continuousAt (x := 0)).tendsto
  have hmem0 : {u : ℝ | (W.card : ℝ) * negPhi u < ε / 2} ∈ 𝓝 (0 : ℝ) :=
    htend0.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem0
  let η : ℝ := min (r / 2) (min ε (min δ (1 / 2)))
  have hη : 0 < η := lt_min (half_pos hr) (lt_min hε (lt_min hδ one_half_pos))
  have hη_r : η < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hη_ε : η ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hη_half : η ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη_phi : (W.card : ℝ) * negPhi η < ε / 2 := by
    have hmem : η ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη]
      exact hη_r
    exact hball hmem
  refine ⟨η, hη, fun x a b hab hx hV hpos hA hxb => ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · exact hxb.trans_le hη_ε
  -- Face entropy barrier `H(t) = ∑_{s ∈ W} (x_s - x_s log x_s)` is nondecreasing on `[a, b]`
  let H : ℝ → ℝ := fun t => ∑ s ∈ W, negPhi (x t s)
  have hHderiv : ∀ t ∈ Icc a b, HasDerivAt H
      (∑ s ∈ W, (-Real.log (x t s)) * N.massActionField k (x t) s) t := fun t ht =>
    HasDerivAt.fun_sum fun s _ => by
      simpa [Function.comp_def] using
        (hasDerivAt_negPhi (hpos t ht s)).comp t (hasDerivAt_pi.1 (hx t ht) s)
  have hHmono : MonotoneOn H (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hHderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hHderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    have hti : t ∈ Icc a b := Ioo_subset_Icc_self ht
    rw [(hHderiv t hti).deriv]
    let xW : W → ℝ := restrictTo W (x t)
    have hxW_pos : ∀ s : W, 0 < xW s := fun s => hpos t hti s.1
    have hxW_sub : xW - x₀W ∈ (restrictSpecies N W).stoichiometricSubspace := by
      rw [restrictSpecies_stoichiometricSubspace]
      have hdiff : x t - z₀ ∈ N.stoichiometricSubspace := by
        have : x t - z₀ = (x t - p) - (z₀ - p) := by abel
        rw [this]
        exact N.stoichiometricSubspace.sub_mem (hV t hti) hz₀V
      exact ⟨x t - z₀, hdiff, by funext s; simp [xW, x₀W, restrictTo]⟩
    have hxW_far : ∃ s : W, R₀ ≤ |Real.log (xW s)| := by
      refine ⟨⟨s₁, hs₁⟩, ?_⟩
      have hs1_le : x t s₁ ≤ ∑ s ∈ W, x t s :=
        Finset.single_le_sum (fun s _ => (hpos t hti s).le) hs₁
      have hs1_lt : x t s₁ < Real.exp (-R₀) := (hs1_le.trans_lt (hA t ht).2).trans_le hδ_exp
      have hlog_lt : Real.log (x t s₁) < -R₀ := by
        have := Real.log_lt_log (hpos t hti s₁) hs1_lt
        rwa [Real.log_exp] at this
      have hneg_ge : R₀ ≤ -Real.log (x t s₁) := by linarith
      exact hneg_ge.trans (neg_le_abs _)
    have hfib : restrictTo W (N.massActionField k (x t)) ∈
        fiber (restrictSpecies N W) lo hi x₀W xW := by
      refine ⟨hxW_pos, hxW_sub, fun r => k r * ∏ s ∈ Wᶜ, x t s ^ N.src r s, fun r => ?_,
        restrictSpecies_massActionField N W k (x t)⟩
      constructor
      · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hm.le _)
          fun s hs => pow_le_pow_left₀ hm.le ((hA t ht).1 s (Finset.mem_compl.mp hs)).1.le _)
          (hk r).le
      · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun s hs => pow_nonneg (hpos t hti s).le _)
          fun s hs => pow_le_pow_left₀ (hpos t hti s).le
            ((hA t ht).1 s (Finset.mem_compl.mp hs)).2 _)
          (hk r).le
    have hdot := hneg xW hxW_pos hxW_sub hxW_far _ hfib
    have heq : ∑ s ∈ W, (-Real.log (x t s)) * N.massActionField k (x t) s =
        -((fun s : W => Real.log (xW s)) ⬝ᵥ restrictTo W (N.massActionField k (x t))) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      rw [← Finset.sum_coe_sort W (fun s => (-Real.log (x t s)) * N.massActionField k (x t) s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [xW, restrictTo, LinearMap.funLeft_apply, neg_mul]
    rw [heq]
    linarith
  have hHab : H a ≤ H b := hHmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  -- At `a`, right-continuity gives `∑_{s ∈ W} x a s ≤ δ ≤ 1/2`, so `∑_{s ∈ W} x a s ≤ H a`
  have hlam_a : ∑ s ∈ W, x a s ≤ δ := by
    have hcont : ContinuousAt (fun τ => ∑ s ∈ W, x τ s) a :=
      (HasDerivAt.fun_sum fun s _ => hasDerivAt_pi.1 (hx a ⟨le_rfl, hab⟩) s).continuousAt
    have htend : Tendsto (fun τ => ∑ s ∈ W, x τ s) (𝓝[>] a) (𝓝 (∑ s ∈ W, x a s)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
      exact (hA t ht).2.le)
  have hsum_a_le : ∑ s ∈ W, x a s ≤ H a := by
    refine Finset.sum_le_sum fun s hs => le_negPhi_of_pos_of_le_one (hpos a ⟨le_rfl, hab⟩ s) ?_
    have h1 : x a s ≤ ∑ s' ∈ W, x a s' :=
      Finset.single_le_sum (fun s' _ => (hpos a ⟨le_rfl, hab⟩ s').le) hs
    linarith [h1, hlam_a, hδ_half]
  -- At `b`, `∑_{s ∈ W} x b s < η ≤ 1/2`, so `H b ≤ |W| * negPhi η < ε / 2`
  have hHb_le : H b ≤ (W.card : ℝ) * negPhi η := by
    calc H b = ∑ s ∈ W, negPhi (x b s) := rfl
      _ ≤ ∑ _s ∈ W, negPhi η := Finset.sum_le_sum fun s hs => by
          have hbs_pos : 0 < x b s := hpos b ⟨hab, le_rfl⟩ s
          have hbs_le : x b s ≤ η :=
            (Finset.single_le_sum (fun s' _ => (hpos b ⟨hab, le_rfl⟩ s').le) hs).trans hxb.le
          exact monotoneOn_negPhi ⟨hbs_pos, hbs_le.trans (by linarith)⟩
            ⟨hη, by linarith⟩ hbs_le
      _ = (W.card : ℝ) * negPhi η := by simp
  linarith

/-- **Single-projected-linkage faces are repulsive in arbitrary dimension.** For a weakly
reversible network with `k > 0`, if the projected network `restrictSpecies N W` has one linkage
class (which can occur even when `N` itself has many linkage classes), then `{x_W = 0}` is
`FaceRepulsive`. -/
theorem faceRepulsive_of_hasOneLinkageClass_restrict (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {W : Finset S}
    (hone : HasOneLinkageClass (restrictSpecies N W)) :
    FaceRepulsive N k W :=
  faceRepulsive_of_isStronglyEndotactic_restrict N hk
    (isStronglyEndotactic_of_isWeaklyReversible_of_hasOneLinkageClass
      (restrictSpecies_isWeaklyReversible N W hwr) hone)

/-- **No boundary ω-limit points, any dimension, from `FaceRepulsive`.** If every non-vertex
coordinate face `{x_W = 0}` is `FaceRepulsive`, then every ω-limit point of a positive trajectory
of a complex-balanced mass-action system is strictly positive. -/
theorem no_boundary_clusterPt_of_faceRepulsive (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    (hrep : ∀ W : Finset S, W.Nonempty →
      (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) → FaceRepulsive N k W)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {y : S → ℝ} (hy : MapClusterPt y atTop x) :
    ∀ s, 0 < y s := by
  classical
  obtain ⟨M, hM, hbdd⟩ := bounded_of_isComplexBalanced N hk hcstar hcb hx hx0
  have hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s := fun t ht s => (hbdd t ht s).1
  set V := N.stoichiometricSubspace with hVdef
  let K : Set (S → ℝ) := Icc 0 (fun _ => M)
  have hK : IsCompact K := isCompact_Icc
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht =>
    ⟨fun s => (hpos t ht s).le, fun s => (hbdd t ht s).2⟩
  let Ω : Set (S → ℝ) := {z | MapClusterPt z atTop x}
  have hΩclosed : IsClosed Ω := isClosed_setOfPred_clusterPt
  have hΩK : ∀ z ∈ Ω, z ∈ K := fun z hz => mem_of_mapClusterPt isClosed_Icc hxK hz
  have hΩc : IsCompact Ω := hK.of_isClosed_subset hΩclosed hΩK
  have hΩnn : ∀ z ∈ Ω, ∀ s, 0 ≤ z s := fun z hz s => (hΩK z hz).1 s
  have hVclosed : IsClosed (V : Set (S → ℝ)) := V.isClosed_of_finiteDimensional
  have hxV : ∀ t, 0 ≤ t → x t - x 0 ∈ V := fun t ht => sub_mem_of_solution N k hx ht
  have hΩV : ∀ z ∈ Ω, z - x 0 ∈ V := fun z hz =>
    mem_of_mapClusterPt (F := {z | z - x 0 ∈ V})
      (hVclosed.preimage (continuous_id.sub continuous_const)) hxV hz
  have hanti := N.antitoneOn_pseudoHelmholtz hk hcstar hcb hx hpos
  have hΩG : ∀ z ∈ Ω, ∀ t, 0 ≤ t → pseudoHelmholtz cstar z ≤ pseudoHelmholtz cstar (x t) :=
    fun z hz t ht => pseudoHelmholtz_le_of_mapClusterPt hanti hz ht
  have hfreq : ∀ z ∈ Ω, ∀ U ∈ 𝓝 z, ∃ t, 0 ≤ t ∧ x t ∈ U := fun z hz U hU =>
    ((mapClusterPt_iff_frequently.1 hz U hU).and_eventually (eventually_ge_atTop 0)).exists.imp
      fun t ht => ⟨ht.2, ht.1⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨sb, hsb⟩ := hbad
  -- Choose a boundary cluster point with a maximal zero set `W`
  let 𝒲 : Finset (Finset S) := univ.filter fun W => W.Nonempty ∧ ∃ z ∈ Ω, ∀ s, z s = 0 ↔ s ∈ W
  have h𝒲y : univ.filter (fun s => y s = 0) ∈ 𝒲 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨sb, ?_⟩, y, hy, fun s => (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_antisymm hsb (hΩnn y hy sb)
  obtain ⟨W, hW𝒲, hWmax⟩ := Finset.exists_max_image 𝒲 Finset.card ⟨_, h𝒲y⟩
  obtain ⟨hWne, y₀, hy₀Ω, hy₀W⟩ := (Finset.mem_filter.1 hW𝒲).2
  have hmaxC : ∀ z ∈ Ω, (∀ s ∈ W, z s = 0) → ∀ s ∉ W, 0 < z s := by
    intro z hz hzW s hs
    by_contra hle
    have hzs : z s = 0 := le_antisymm (not_lt.1 hle) (hΩnn z hz s)
    let W' : Finset S := univ.filter fun s => z s = 0
    have hW' : W' ∈ 𝒲 := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨s, by simp [W', hzs]⟩, z, hz, fun s => (by simp [W'])⟩
    have hsub : W ⊂ W' := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun s' hs' => by simp [W', hzW s' hs'], ?_⟩
      intro heq
      exact hs (heq ▸ (by simp [W', hzs] : s ∈ W'))
    exact absurd (hWmax W' hW') (not_le.2 (Finset.card_lt_card hsub))
  have hy₀W' : ∀ s ∈ W, y₀ s = 0 := fun s hs => (hy₀W s).2 hs
  obtain ⟨s₁, hs₁⟩ := hWne
  by_cases hinj : ∀ v ∈ V, (∀ s, y₀ s = 0 → v s = 0) → v = 0
  · -- Vertex case: the pseudo-Helmholtz function drops strictly near `y₀`
    obtain ⟨ε, hε, hlt⟩ := exists_pseudoHelmholtz_lt V hcstar (hΩnn y₀ hy₀Ω) hinj
    let U : Set (S → ℝ) := ⋂ s, {z | |z s - y₀ s| < ε}
    have hU : U ∈ 𝓝 y₀ := by
      refine (isOpen_iInter_of_finite fun s => isOpen_lt
        ((continuous_apply s).sub continuous_const).abs continuous_const).mem_nhds ?_
      simp [hε]
    obtain ⟨t, ht, hxt⟩ := hfreq y₀ hy₀Ω U hU
    have hmem : x t - y₀ ∈ V := by
      have : x t - y₀ = (x t - x 0) - (y₀ - x 0) := by abel
      rw [this]; exact V.sub_mem (hxV t ht) (hΩV y₀ hy₀Ω)
    have h1 := hlt (x t) hmem (hpos t ht) (fun s => by simpa [U] using Set.mem_iInter.1 hxt s)
      ⟨s₁, hy₀W' s₁ hs₁⟩
    have h2 := hΩG y₀ hy₀Ω t ht
    linarith
  -- Non-vertex case: apply generalized `FaceRepulsive`
  push Not at hinj
  obtain ⟨v, hvV, hvW, hv0⟩ := hinj
  have hrepW := hrep W ⟨s₁, hs₁⟩ ⟨v, hvV, hv0, fun s hs => hvW s (hy₀W' s hs)⟩
  let lamf : (S → ℝ) → ℝ := fun z => ∑ s ∈ W, z s
  have hlamf_cont : Continuous lamf := continuous_finsetSum _ fun s _ => continuous_apply s
  have hlam_pos : ∀ t, 0 ≤ t → 0 < lamf (x t) := fun t ht =>
    Finset.sum_pos (fun s _ => hpos t ht s) ⟨s₁, hs₁⟩
  have hxy : ∀ t, 0 ≤ t → x t - y₀ ∈ V := fun t ht => by
    have : x t - y₀ = (x t - x 0) - (y₀ - x 0) := by abel
    rw [this]; exact V.sub_mem (hxV t ht) (hΩV y₀ hy₀Ω)
  let C : Set (S → ℝ) := Ω ∩ {z | ∀ s ∈ W, z s = 0}
  have hCclosed : IsClosed {z : S → ℝ | ∀ s ∈ W, z s = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun s _ => isClosed_eq (continuous_apply s) continuous_const
  have hCc : IsCompact C := hΩc.inter_right hCclosed
  have hCne : C.Nonempty := ⟨y₀, hy₀Ω, hy₀W'⟩
  have hmin : ∀ s, ∃ z ∈ C, IsMinOn (fun z : S → ℝ => z s) C z := fun s =>
    hCc.exists_isMinOn hCne (continuous_apply s).continuousOn
  choose zmin hzminC hzmin using hmin
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_le_forall
    (fun s => if s ∈ W then 1 else zmin s s) (fun s => by
      by_cases hs : s ∈ W
      · simp [hs]
      · simp only [hs, ite_false]
        exact hmaxC _ (hzminC s).1 (hzminC s).2 s hs)
  let m : ℝ := min (m₀ / 2) M
  have hm : 0 < m := lt_min (half_pos hm₀) hM
  have hmC : ∀ z ∈ C, ∀ s ∉ W, m < z s := by
    intro z hz s hs
    have h1 := hm₀le s
    simp only [hs, ite_false] at h1
    have h2 : zmin s s ≤ z s := hzmin s hz
    have : m ≤ m₀ / 2 := min_le_left _ _
    linarith
  obtain ⟨δ, hδ, hrepx⟩ := hrepW y₀ hy₀W' m M hm (min_le_right _ _)
  let A : Set (S → ℝ) := {z | ∀ s ∉ W, m < z s} ∩ {z | lamf z < δ}
  have hAopen : IsOpen A :=
    (isOpen_setOf_forall_notMem_lt W m).inter (isOpen_lt hlamf_cont continuous_const)
  have hxcont : ContinuousOn x (Ici 0) := fun t ht =>
    (hx t ht).continuousAt.continuousWithinAt
  have hexit : ∀ T, 0 ≤ T → ∀ ε > 0, ∃ u, T ≤ u ∧ lamf (x u) < ε ∧ ∃ s ∉ W, x u s ≤ m := by
    intro T hT ε hε
    obtain ⟨σ, hσ, hσmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT)
      (hlamf_cont.comp_continuousOn (hxcont.mono fun u (hu : u ∈ Icc 0 T) => (hu.1 : (0 : ℝ) ≤ u)))
    have hσpos : 0 < lamf (x σ) := hlam_pos σ hσ.1
    let ε'' := min ε (min (lamf (x σ)) δ)
    have hε'' : 0 < ε'' := lt_min hε (lt_min hσpos hδ)
    have hε''σ : ε'' ≤ lamf (x σ) := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨η, hη, hrep_η⟩ := hrepx ε'' hε''
    let U : Set (S → ℝ) := {z | lamf z < η} ∩ {z | ∀ s ∉ W, m < z s}
    have hU : U ∈ 𝓝 y₀ := by
      refine ((isOpen_lt hlamf_cont continuous_const).inter
        (isOpen_setOf_forall_notMem_lt W m)).mem_nhds ?_
      refine ⟨?_, hmC y₀ ⟨hy₀Ω, hy₀W'⟩⟩
      change lamf y₀ < η
      simp only [lamf, Finset.sum_eq_zero hy₀W']
      exact hη
    obtain ⟨t, htT, hxt⟩ : ∃ t, T ≤ t ∧ x t ∈ U := by
      have := ((mapClusterPt_iff_frequently.1 hy₀Ω U hU).and_eventually
        (eventually_ge_atTop T)).exists
      exact this.imp fun t ht => ⟨ht.2, ht.1⟩
    have ht0 : 0 ≤ t := hT.trans htT
    let B : Set ℝ := Icc 0 t ∩ {u | x u ∉ A}
    have hBc : IsCompact B := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      exact (hxcont.mono fun u (hu : u ∈ Icc 0 t) => (hu.1 : (0 : ℝ) ≤ u))
        |>.preimage_isClosed_of_isClosed isClosed_Icc hAopen.isClosed_compl
    have hstep : ∀ a, 0 ≤ a → a ≤ t → (∀ u, a < u → u < t → x u ∈ A) → lamf (x a) < ε'' := by
      intro a ha hat hA'
      exact hrep_η x a t hat (fun u hu => hx u (ha.trans hu.1))
        (fun u hu => hxy u (ha.trans hu.1)) (fun u hu => hpos u (ha.trans hu.1))
        (fun u hu => ⟨fun s hs => ⟨(hA' u hu.1 hu.2).1 s hs, (hbdd u (ha.trans hu.1.le) s).2⟩,
          (hA' u hu.1 hu.2).2⟩) hxt.1
    have hBne : B.Nonempty := by
      by_contra hB
      have hall : ∀ u, 0 < u → u < t → x u ∈ A := fun u hu0 hut => by
        by_contra hu
        exact hB ⟨u, ⟨hu0.le, hut.le⟩, hu⟩
      have h1 := hstep 0 le_rfl ht0 hall
      have h2 : lamf (x σ) ≤ lamf (x 0) := hσmin (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)
      linarith
    obtain ⟨u, hu, humax⟩ := hBc.exists_isMaxOn hBne continuousOn_id
    have hu0 : 0 ≤ u := hu.1.1
    have hlu' : lamf (x u) < ε'' := hstep u hu0 hu.1.2 fun w huw hwt => by
      by_contra hw
      have hwu : w ≤ u := humax ⟨⟨hu0.trans huw.le, hwt.le⟩, hw⟩
      exact absurd hwu (not_le.2 huw)
    refine ⟨u, ?_, hlu'.trans_le (min_le_left _ _), ?_⟩
    · by_contra huT
      have h1 : lamf (x σ) ≤ lamf (x u) := hσmin ⟨hu0, (not_le.1 huT).le⟩
      linarith
    · by_contra hall
      push Not at hall
      exact hu.2 ⟨hall, hlu'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  let F : ℝ → Set (S → ℝ) := fun ε => {z | lamf z ≤ ε} ∩ {z | ∃ s ∉ W, z s ≤ m}
  have hFclosed : ∀ ε, IsClosed (F ε) := fun ε => by
    refine IsClosed.inter (isClosed_le hlamf_cont continuous_const) ?_
    have : {z : S → ℝ | ∃ s ∉ W, z s ≤ m} = ⋃ s ∈ (Wᶜ : Finset S), {z | z s ≤ m} := by
      ext z; simp
    rw [this]
    exact isClosed_biUnion_finset fun s _ => isClosed_le (continuous_apply s) continuous_const
  have hclF : ∀ ε > 0, ∃ z ∈ F ε, z ∈ Ω := fun ε hε => by
    obtain ⟨z, hzF, hz⟩ := exists_mapClusterPt_mem hK (hFclosed ε) hxK
      (Filter.frequently_atTop.2 fun a => by
        obtain ⟨u, hu, hlu, hsu⟩ := hexit (max a 0) (le_max_right _ _) ε hε
        exact ⟨u, (le_max_left _ _).trans hu, hlu.le, hsu⟩)
    exact ⟨z, hzF, hz⟩
  let K' : Set (S → ℝ) := Ω ∩ {z | ∃ s ∉ W, z s ≤ m}
  have hK'c : IsCompact K' := hΩc.inter_right (by
    have : {z : S → ℝ | ∃ s ∉ W, z s ≤ m} = ⋃ s ∈ (Wᶜ : Finset S), {z | z s ≤ m} := by
      ext z; simp
    rw [this]
    exact isClosed_biUnion_finset fun s _ => isClosed_le (continuous_apply s) continuous_const)
  obtain ⟨z₁, hz₁F, hz₁Ω⟩ := hclF 1 one_pos
  obtain ⟨z₂, hz₂, hz₂min⟩ := hK'c.exists_isMinOn ⟨z₁, hz₁Ω, hz₁F.2⟩ hlamf_cont.continuousOn
  have hlam_K' : ∀ z ∈ K', 0 < lamf z := by
    intro z hz
    by_contra hle
    have hzW : ∀ s ∈ W, z s = 0 := by
      have hsum0 : lamf z = 0 :=
        le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun s _ => hΩnn z hz.1 s)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hΩnn z hz.1 s).1 hsum0
    obtain ⟨s, hs, hsm⟩ := hz.2
    exact absurd hsm (not_le.2 (hmC z ⟨hz.1, hzW⟩ s hs))
  have hε₀ := hlam_K' z₂ hz₂
  obtain ⟨z₃, hz₃F, hz₃Ω⟩ := hclF (lamf z₂ / 2) (half_pos hε₀)
  have h1 : lamf z₂ ≤ lamf z₃ := hz₂min ⟨hz₃Ω, hz₃F.2⟩
  have h2 : lamf z₃ ≤ lamf z₂ / 2 := hz₃F.1
  linarith

/-- **No boundary ω-limit points from `FaceRepulsive`, without complex balance.** If every
nonempty coordinate face `{x_W = 0}` (vertices included) is `FaceRepulsive`, then every cluster
point of a bounded forward positive trajectory is strictly positive. -/
theorem no_boundary_clusterPt_of_forall_faceRepulsive (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    (hrep : ∀ W : Finset S, W.Nonempty → FaceRepulsive N k W)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {M : ℝ} (hM : 0 < M)
    (hle : ∀ t, 0 ≤ t → ∀ s, x t s ≤ M) {y : S → ℝ} (hy : MapClusterPt y atTop x) :
    ∀ s, 0 < y s := by
  classical
  have hpos := pos_of_pos_zero N (fun r => (hk r).le) hx hx0
  have hbdd : ∀ t, 0 ≤ t → ∀ s, 0 < x t s ∧ x t s ≤ M := fun t ht s =>
    ⟨hpos t ht s, hle t ht s⟩
  set V := N.stoichiometricSubspace with hVdef
  let K : Set (S → ℝ) := Icc 0 (fun _ => M)
  have hK : IsCompact K := isCompact_Icc
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht =>
    ⟨fun s => (hpos t ht s).le, fun s => (hbdd t ht s).2⟩
  let Ω : Set (S → ℝ) := {z | MapClusterPt z atTop x}
  have hΩclosed : IsClosed Ω := isClosed_setOfPred_clusterPt
  have hΩK : ∀ z ∈ Ω, z ∈ K := fun z hz => mem_of_mapClusterPt isClosed_Icc hxK hz
  have hΩc : IsCompact Ω := hK.of_isClosed_subset hΩclosed hΩK
  have hΩnn : ∀ z ∈ Ω, ∀ s, 0 ≤ z s := fun z hz s => (hΩK z hz).1 s
  have hVclosed : IsClosed (V : Set (S → ℝ)) := V.isClosed_of_finiteDimensional
  have hxV : ∀ t, 0 ≤ t → x t - x 0 ∈ V := fun t ht => sub_mem_of_solution N k hx ht
  have hΩV : ∀ z ∈ Ω, z - x 0 ∈ V := fun z hz =>
    mem_of_mapClusterPt (F := {z | z - x 0 ∈ V})
      (hVclosed.preimage (continuous_id.sub continuous_const)) hxV hz
  by_contra hbad
  push Not at hbad
  obtain ⟨sb, hsb⟩ := hbad
  let 𝒲 : Finset (Finset S) := univ.filter fun W => W.Nonempty ∧ ∃ z ∈ Ω, ∀ s, z s = 0 ↔ s ∈ W
  have h𝒲y : univ.filter (fun s => y s = 0) ∈ 𝒲 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨sb, ?_⟩, y, hy, fun s => (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_antisymm hsb (hΩnn y hy sb)
  obtain ⟨W, hW𝒲, hWmax⟩ := Finset.exists_max_image 𝒲 Finset.card ⟨_, h𝒲y⟩
  obtain ⟨hWne, y₀, hy₀Ω, hy₀W⟩ := (Finset.mem_filter.1 hW𝒲).2
  have hmaxC : ∀ z ∈ Ω, (∀ s ∈ W, z s = 0) → ∀ s ∉ W, 0 < z s := by
    intro z hz hzW s hs
    by_contra hle'
    have hzs : z s = 0 := le_antisymm (not_lt.1 hle') (hΩnn z hz s)
    let W' : Finset S := univ.filter fun s => z s = 0
    have hW' : W' ∈ 𝒲 := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨s, by simp [W', hzs]⟩, z, hz, fun s => (by simp [W'])⟩
    have hsub : W ⊂ W' := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun s' hs' => by simp [W', hzW s' hs'], ?_⟩
      intro heq
      exact hs (heq ▸ (by simp [W', hzs] : s ∈ W'))
    exact absurd (hWmax W' hW') (not_le.2 (Finset.card_lt_card hsub))
  have hy₀W' : ∀ s ∈ W, y₀ s = 0 := fun s hs => (hy₀W s).2 hs
  obtain ⟨s₁, hs₁⟩ := hWne
  have hrepW := hrep W ⟨s₁, hs₁⟩
  let lamf : (S → ℝ) → ℝ := fun z => ∑ s ∈ W, z s
  have hlamf_cont : Continuous lamf := continuous_finsetSum _ fun s _ => continuous_apply s
  have hlam_pos : ∀ t, 0 ≤ t → 0 < lamf (x t) := fun t ht =>
    Finset.sum_pos (fun s _ => hpos t ht s) ⟨s₁, hs₁⟩
  have hxy : ∀ t, 0 ≤ t → x t - y₀ ∈ V := fun t ht => by
    have : x t - y₀ = (x t - x 0) - (y₀ - x 0) := by abel
    rw [this]; exact V.sub_mem (hxV t ht) (hΩV y₀ hy₀Ω)
  let C : Set (S → ℝ) := Ω ∩ {z | ∀ s ∈ W, z s = 0}
  have hCclosed : IsClosed {z : S → ℝ | ∀ s ∈ W, z s = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun s _ => isClosed_eq (continuous_apply s) continuous_const
  have hCc : IsCompact C := hΩc.inter_right hCclosed
  have hCne : C.Nonempty := ⟨y₀, hy₀Ω, hy₀W'⟩
  have hmin : ∀ s, ∃ z ∈ C, IsMinOn (fun z : S → ℝ => z s) C z := fun s =>
    hCc.exists_isMinOn hCne (continuous_apply s).continuousOn
  choose zmin hzminC hzmin using hmin
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_le_forall
    (fun s => if s ∈ W then 1 else zmin s s) (fun s => by
      by_cases hs : s ∈ W
      · simp [hs]
      · simp only [hs, ite_false]
        exact hmaxC _ (hzminC s).1 (hzminC s).2 s hs)
  let m : ℝ := min (m₀ / 2) M
  have hm : 0 < m := lt_min (half_pos hm₀) hM
  have hmC : ∀ z ∈ C, ∀ s ∉ W, m < z s := by
    intro z hz s hs
    have h1 := hm₀le s
    simp only [hs, ite_false] at h1
    have h2 : zmin s s ≤ z s := hzmin s hz
    have : m ≤ m₀ / 2 := min_le_left _ _
    linarith
  obtain ⟨δ, hδ, hrepx⟩ := hrepW y₀ hy₀W' m M hm (min_le_right _ _)
  let A : Set (S → ℝ) := {z | ∀ s ∉ W, m < z s} ∩ {z | lamf z < δ}
  have hAopen : IsOpen A :=
    (isOpen_setOf_forall_notMem_lt W m).inter (isOpen_lt hlamf_cont continuous_const)
  have hxcont : ContinuousOn x (Ici 0) := fun t ht =>
    (hx t ht).continuousAt.continuousWithinAt
  have hexit : ∀ T, 0 ≤ T → ∀ ε > 0, ∃ u, T ≤ u ∧ lamf (x u) < ε ∧ ∃ s ∉ W, x u s ≤ m := by
    intro T hT ε hε
    obtain ⟨σ, hσ, hσmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT)
      (hlamf_cont.comp_continuousOn (hxcont.mono fun u (hu : u ∈ Icc 0 T) => (hu.1 : (0 : ℝ) ≤ u)))
    have hσpos : 0 < lamf (x σ) := hlam_pos σ hσ.1
    let ε'' := min ε (min (lamf (x σ)) δ)
    have hε'' : 0 < ε'' := lt_min hε (lt_min hσpos hδ)
    have hε''σ : ε'' ≤ lamf (x σ) := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨η, hη, hrep_η⟩ := hrepx ε'' hε''
    let U : Set (S → ℝ) := {z | lamf z < η} ∩ {z | ∀ s ∉ W, m < z s}
    have hU : U ∈ 𝓝 y₀ := by
      refine ((isOpen_lt hlamf_cont continuous_const).inter
        (isOpen_setOf_forall_notMem_lt W m)).mem_nhds ?_
      refine ⟨?_, hmC y₀ ⟨hy₀Ω, hy₀W'⟩⟩
      change lamf y₀ < η
      simp only [lamf, Finset.sum_eq_zero hy₀W']
      exact hη
    obtain ⟨t, htT, hxt⟩ : ∃ t, T ≤ t ∧ x t ∈ U := by
      have := ((mapClusterPt_iff_frequently.1 hy₀Ω U hU).and_eventually
        (eventually_ge_atTop T)).exists
      exact this.imp fun t ht => ⟨ht.2, ht.1⟩
    have ht0 : 0 ≤ t := hT.trans htT
    let B : Set ℝ := Icc 0 t ∩ {u | x u ∉ A}
    have hBc : IsCompact B := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      exact (hxcont.mono fun u (hu : u ∈ Icc 0 t) => (hu.1 : (0 : ℝ) ≤ u))
        |>.preimage_isClosed_of_isClosed isClosed_Icc hAopen.isClosed_compl
    have hstep : ∀ a, 0 ≤ a → a ≤ t → (∀ u, a < u → u < t → x u ∈ A) → lamf (x a) < ε'' := by
      intro a ha hat hA'
      exact hrep_η x a t hat (fun u hu => hx u (ha.trans hu.1))
        (fun u hu => hxy u (ha.trans hu.1)) (fun u hu => hpos u (ha.trans hu.1))
        (fun u hu => ⟨fun s hs => ⟨(hA' u hu.1 hu.2).1 s hs, (hbdd u (ha.trans hu.1.le) s).2⟩,
          (hA' u hu.1 hu.2).2⟩) hxt.1
    have hBne : B.Nonempty := by
      by_contra hB
      have hall : ∀ u, 0 < u → u < t → x u ∈ A := fun u hu0 hut => by
        by_contra hu
        exact hB ⟨u, ⟨hu0.le, hut.le⟩, hu⟩
      have h1 := hstep 0 le_rfl ht0 hall
      have h2 : lamf (x σ) ≤ lamf (x 0) := hσmin (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)
      linarith
    obtain ⟨u, hu, humax⟩ := hBc.exists_isMaxOn hBne continuousOn_id
    have hu0 : 0 ≤ u := hu.1.1
    have hlu' : lamf (x u) < ε'' := hstep u hu0 hu.1.2 fun w huw hwt => by
      by_contra hw
      have hwu : w ≤ u := humax ⟨⟨hu0.trans huw.le, hwt.le⟩, hw⟩
      exact absurd hwu (not_le.2 huw)
    refine ⟨u, ?_, hlu'.trans_le (min_le_left _ _), ?_⟩
    · by_contra huT
      have h1 : lamf (x σ) ≤ lamf (x u) := hσmin ⟨hu0, (not_le.1 huT).le⟩
      linarith
    · by_contra hall
      push Not at hall
      exact hu.2 ⟨hall, hlu'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  let F : ℝ → Set (S → ℝ) := fun ε => {z | lamf z ≤ ε} ∩ {z | ∃ s ∉ W, z s ≤ m}
  have hFclosed : ∀ ε, IsClosed (F ε) := fun ε => by
    refine IsClosed.inter (isClosed_le hlamf_cont continuous_const) ?_
    have : {z : S → ℝ | ∃ s ∉ W, z s ≤ m} = ⋃ s ∈ (Wᶜ : Finset S), {z | z s ≤ m} := by
      ext z; simp
    rw [this]
    exact isClosed_biUnion_finset fun s _ => isClosed_le (continuous_apply s) continuous_const
  have hclF : ∀ ε > 0, ∃ z ∈ F ε, z ∈ Ω := fun ε hε => by
    obtain ⟨z, hzF, hz⟩ := exists_mapClusterPt_mem hK (hFclosed ε) hxK
      (Filter.frequently_atTop.2 fun a => by
        obtain ⟨u, hu, hlu, hsu⟩ := hexit (max a 0) (le_max_right _ _) ε hε
        exact ⟨u, (le_max_left _ _).trans hu, hlu.le, hsu⟩)
    exact ⟨z, hzF, hz⟩
  let K' : Set (S → ℝ) := Ω ∩ {z | ∃ s ∉ W, z s ≤ m}
  have hK'c : IsCompact K' := hΩc.inter_right (by
    have : {z : S → ℝ | ∃ s ∉ W, z s ≤ m} = ⋃ s ∈ (Wᶜ : Finset S), {z | z s ≤ m} := by
      ext z; simp
    rw [this]
    exact isClosed_biUnion_finset fun s _ => isClosed_le (continuous_apply s) continuous_const)
  obtain ⟨z₁, hz₁F, hz₁Ω⟩ := hclF 1 one_pos
  obtain ⟨z₂, hz₂, hz₂min⟩ := hK'c.exists_isMinOn ⟨z₁, hz₁Ω, hz₁F.2⟩ hlamf_cont.continuousOn
  have hlam_K' : ∀ z ∈ K', 0 < lamf z := by
    intro z hz
    by_contra hle'
    have hzW : ∀ s ∈ W, z s = 0 := by
      have hsum0 : lamf z = 0 :=
        le_antisymm (not_lt.1 hle') (Finset.sum_nonneg fun s _ => hΩnn z hz.1 s)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hΩnn z hz.1 s).1 hsum0
    obtain ⟨s, hs, hsm⟩ := hz.2
    exact absurd hsm (not_le.2 (hmC z ⟨hz.1, hzW⟩ s hs))
  have hε₀ := hlam_K' z₂ hz₂
  obtain ⟨z₃, hz₃F, hz₃Ω⟩ := hclF (lamf z₂ / 2) (half_pos hε₀)
  have h1 : lamf z₂ ≤ lamf z₃ := hz₂min ⟨hz₃Ω, hz₃F.2⟩
  have h2 : lamf z₃ ≤ lamf z₂ / 2 := hz₃F.1
  linarith

/-! ### Section 4: Unified arbitrary-dimension (`d ≥ 4`) multi-linkage Global Attractor Theorem -/

/-- **Unified face repulsion criterion.** For a weakly reversible network with `k > 0`, any
nonempty face `W` that either has codimension at most two (`finrank (S|_W) ≤ 2`), has an interior
transverse cone (`InteriorCone N W`), or has a strongly endotactic projection
(`IsStronglyEndotactic (restrictSpecies N W)`) is `FaceRepulsive`. -/
theorem faceRepulsive_of_le_two_or_cone_or_stronglyEndotactic (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {W : Finset S}
    (hW : W.Nonempty)
    (hcond : Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) ≤ 2 ∨
      InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W)) :
    FaceRepulsive N k W := by
  rcases hcond with hdim2 | hcone | hse
  · by_cases hprop : ∃ u₀ : S → ℝ, ∀ w ∈ N.stoichiometricSubspace, ∃ μ : ℝ, ∀ s ∈ W,
        w s = μ * u₀ s
    · exact faceRepulsive_of_transverseRepulsive
        (transverseRepulsive_of_proportional N hwr hk hW hprop)
    · by_cases hc : InteriorCone N W
      · exact faceRepulsive_of_transverseRepulsive (transverseRepulsive_of_cone N hwr hk hc)
      · exact faceRepulsive_of_transverseRepulsive
          (transverseRepulsive_of_edge N hwr hk hdim2 hc)
  · exact faceRepulsive_of_transverseRepulsive (transverseRepulsive_of_cone N hwr hk hcone)
  · exact faceRepulsive_of_isStronglyEndotactic_restrict N hk hse

/-- **Persistence in arbitrary dimension `d ≥ 1` under the high-dimensional face criterion.**
For a complex-balanced mass-action system in any stoichiometric dimension `d` (with any number of
species and linkage classes), if every non-vertex coordinate face `W` of codimension at least three
(`3 ≤ finrank (S|_W)`) has either an interior transverse cone or a strongly endotactic projection
`restrictSpecies N W`, then every forward positive trajectory is uniformly persistent. -/
theorem persistent_of_highDim_faceCriterion (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    (hface : ∀ W : Finset S, W.Nonempty →
      (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
      3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
      InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s := by
  have hwr := isWeaklyReversible_of_isComplexBalanced N hk hcstar hcb
  refine persistent_of_forall_clusterPt_pos N hk hcstar hcb hx hx0 fun _ hy =>
    no_boundary_clusterPt_of_faceRepulsive N hk hcstar hcb (fun W hW hker => ?_) hx hx0 hy
  refine faceRepulsive_of_le_two_or_cone_or_stronglyEndotactic N hwr hk hW ?_
  by_cases hle2 : Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) ≤ 2
  · exact Or.inl hle2
  · exact Or.inr (hface W hW hker (by omega))

/-- **Global Attractor Conjecture in arbitrary dimension `d ≥ 1` under the high-dimensional face
criterion (convergence form).** -/
theorem tendsto_equilibrium_of_highDim_faceCriterion (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    (hface : ∀ W : Finset S, W.Nonempty →
      (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
      3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
      InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {ceq : S → ℝ} (hceq : ∀ s, 0 < ceq s)
    (hclass : ceq - x 0 ∈ N.stoichiometricSubspace) (heq : N.massActionField k ceq = 0) :
    Tendsto x atTop (𝓝 ceq) :=
  tendsto_equilibrium_of_persistent N hk hcstar hcb hx hx0
    (persistent_of_highDim_faceCriterion N hk hcstar hcb hface hx hx0) hceq hclass heq

/-- **Global Attractor Conjecture in arbitrary dimension `d ≥ 1` (existence, uniqueness, and
global attraction).** Strictly subsumes Anderson (2011), Pantea (2012, `d ≤ 3`), and
Gopalkrishnan–Miller–Shiu (2014, Thm 1.2), and applies to multi-linkage non-strongly-endotactic
networks in `d ≥ 4`. -/
theorem globalAttractor_of_highDim_faceCriterion (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    (hface : ∀ W : Finset S, W.Nonempty →
      (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
      3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
      InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! ceq : S → ℝ, (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k ceq = 0 ∧ N.IsComplexBalanced k ceq ∧
      ∀ x : ℝ → S → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) →
        Tendsto x atTop (𝓝 ceq) := by
  obtain ⟨ceq, ⟨hceq, hclass, heq⟩, huniq⟩ :=
    N.existsUnique_equilibrium_of_isComplexBalanced hk hcstar hcb hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq,
    N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hceq heq,
    fun x hx0 hx => tendsto_equilibrium_of_highDim_faceCriterion N hk hcstar hcb hface hx
      (hx0 ▸ hx₀) hceq (hx0 ▸ hclass) heq⟩,
    fun y ⟨hy, hyClass, hyEq, _, _⟩ => huniq y ⟨hy, hyClass, hyEq⟩⟩

/-- **Global Attractor Conjecture in stoichiometric dimension `d ≤ 4` (codimension-3 face
criterion).** In dimension at most four, every non-vertex face has `finrank (S|_W) ≤ 3`, and faces
with `finrank (S|_W) ≤ 2` are unconditionally repulsive. Thus the Global Attractor Conjecture
holds as soon as every codimension-three face (`finrank (S|_W) = 3`) has either an interior
transverse cone or a strongly endotactic projection `restrictSpecies N W`. -/
theorem globalAttractor_of_finrank_le_four (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 4)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    (hcodim3 : ∀ W : Finset S, W.Nonempty →
      Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) = 3 →
      InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! ceq : S → ℝ, (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k ceq = 0 ∧ N.IsComplexBalanced k ceq ∧
      ∀ x : ℝ → S → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) →
        Tendsto x atTop (𝓝 ceq) := by
  refine globalAttractor_of_highDim_faceCriterion N hk hcstar hcb (fun W hW hker hge3 => ?_) hx₀
  have hlt := finrank_map_restrictTo_lt N.stoichiometricSubspace W hker
  exact hcodim3 W hW (by omega)

/-- **Persistence in arbitrary dimension without complex balance (bounded trajectories).**
For a weakly reversible mass-action system with `k > 0`, if every nonempty coordinate face `W`
with `3 ≤ finrank (S|_W)` has either an interior transverse cone or a strongly endotactic
projection, then every bounded forward positive trajectory stays uniformly away from the
boundary. -/
theorem persistent_of_bounded_of_highDim_faceCriterion (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    (hface : ∀ W : Finset S, W.Nonempty →
      3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
      InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {M : ℝ} (hle : ∀ t, 0 ≤ t → ∀ s, x t s ≤ M) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s := by
  have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
  have hle' : ∀ t, 0 ≤ t → ∀ s, x t s ≤ max M 1 := fun t ht s =>
    (hle t ht s).trans (le_max_left _ _)
  refine persistent_of_forall_clusterPt_pos_of_bounded N hk hx hx0 hle' fun _ hy =>
    no_boundary_clusterPt_of_forall_faceRepulsive N hk (fun W hW => ?_) hx hx0 hM hle' hy
  refine faceRepulsive_of_le_two_or_cone_or_stronglyEndotactic N hwr hk hW ?_
  by_cases hle2 : Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) ≤ 2
  · exact Or.inl hle2
  · exact Or.inr (hface W hW (by omega))

end Domains.Biology.Dynamics.HighDimGAC
