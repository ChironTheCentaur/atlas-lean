/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D

/-!
# The topology step of Isakov's argument (AH86, rung 5)

Isakov's singular solutions can only be placed in the component `G` of `Ω \ (D̄₁ ∪ D̄₂)` that is
reached from outside, so the exclusion step only rules out *exposed* points: points of `∂D₁`
in the closure of `G` and outside `D̄₂`. This file shows that this is enough, using that
`Ω \ D̄_j` is connected.

* `exists_exposed_point`: if `D₁ ⊄ D̄₂` and `Ω \ D̄₂` is preconnected, some point of `∂D₁` lies in
  the closure of `G` and outside `D̄₂`.
* `isakov_closure_eq`: if no exposed point exists for either inclusion, `D̄₁ = D̄₂`.
* `isakov_eq_of_regular`: for regular open inclusions (`interior (closure D) = D`), `D₁ = D₂`.
* `exists_exposed_point_ball`: witness: two concentric balls of different radii have an
  exposed point, so the hypothesis of `isakov_closure_eq` genuinely fails when `D₁ ≠ D₂`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovTopology3D

open Set Metric Topology
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D

/-- The component of `Ω \ (D̄₁ ∪ D̄₂)` containing a reference point `p` (taken near `∂Ω` in
applications), where the poles of the singular solutions live. -/
def outerComp (Ω D₁ D₂ : Set R3) (p : R3) : Set R3 :=
  connectedComponentIn (Ω \ (closure D₁ ∪ closure D₂)) p

theorem isOpen_outerComp {Ω D₁ D₂ : Set R3} (hΩ : IsOpen Ω) (p : R3) :
    IsOpen (outerComp Ω D₁ D₂ p) :=
  (hΩ.sdiff (isClosed_closure.union isClosed_closure)).connectedComponentIn

theorem outerComp_comm (Ω D₁ D₂ : Set R3) (p : R3) : outerComp Ω D₁ D₂ p = outerComp Ω D₂ D₁ p := by
  simp [outerComp, union_comm]

/-- **Exposed boundary point.** If `D₁ ⊄ D̄₂` (with `D₁ ⊆ Ω`) and `Ω \ D̄₂` is preconnected, then
some `x₀ ∈ ∂D₁` lies in the closure of the outer component and outside `D̄₂`. -/
theorem exists_exposed_point {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hD₁Ω : D₁ ⊆ Ω)
    (hconn : IsPreconnected (Ω \ closure D₂)) (hp : p ∈ Ω \ (closure D₁ ∪ closure D₂))
    (hnot : ¬ D₁ ⊆ closure D₂) :
    ∃ x₀ ∈ frontier D₁, x₀ ∈ closure (outerComp Ω D₁ D₂ p) ∧ x₀ ∉ closure D₂ := by
  set W := Ω \ closure D₂
  set G := outerComp Ω D₁ D₂ p
  have hGo : IsOpen G := isOpen_outerComp hΩ p
  have hGsub : G ⊆ Ω \ (closure D₁ ∪ closure D₂) := connectedComponentIn_subset _ _
  have hGW : G ⊆ W := fun x hx => ⟨(hGsub hx).1, fun h => (hGsub hx).2 (Or.inr h)⟩
  have hGD : ∀ x ∈ G, x ∉ closure D₁ := fun x hx h => (hGsub hx).2 (Or.inl h)
  obtain ⟨z, hzD, hzc⟩ := not_subset.mp hnot
  -- `G` is not all of `W`: it misses `z ∈ D₁`
  have hWG : ¬ W ⊆ G := fun h => hGD z (h ⟨hD₁Ω hzD, hzc⟩) (subset_closure hzD)
  have hpG : p ∈ G := mem_connectedComponentIn hp
  -- so `closure G ∩ W ⊄ G`
  have hnc : ¬ closure G ∩ W ⊆ G := fun h =>
    hWG (hconn.subset_of_closure_inter_subset hGo ⟨p, hGW hpG, hpG⟩ h)
  obtain ⟨x₀, ⟨hx₀G, hx₀W⟩, hx₀n⟩ := not_subset.mp hnc
  refine ⟨x₀, ?_, hx₀G, hx₀W.2⟩
  -- `x₀ ∈ D̄₁`: otherwise a ball around it lies in `Ω \ (D̄₁ ∪ D̄₂)`, meets `G`, so lies in `G`
  have hx₀D : x₀ ∈ closure D₁ := by
    by_contra hc
    have hopen : IsOpen (Ω \ (closure D₁ ∪ closure D₂)) :=
      hΩ.sdiff (isClosed_closure.union isClosed_closure)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hx₀W.1, fun h => h.elim hc hx₀W.2⟩
    obtain ⟨q, hqG, hqb⟩ := Metric.mem_closure_iff.mp hx₀G ε hε
    have hqb' : q ∈ ball x₀ ε := by rw [mem_ball, dist_comm]; exact hqb
    have hsub : ball x₀ ε ⊆ G := by
      have hq : connectedComponentIn (Ω \ (closure D₁ ∪ closure D₂)) q = G :=
        connectedComponentIn_eq hqG |>.symm
      rw [← hq]
      exact (convex_ball x₀ ε).isPreconnected.subset_connectedComponentIn hqb' hball
    exact hx₀n (hsub (mem_ball_self hε))
  -- `x₀ ∉ interior D₁`: every neighbourhood meets `G`, which avoids `D̄₁`
  refine ⟨hx₀D, fun hint => ?_⟩
  obtain ⟨q, hqi, hqG⟩ := mem_closure_iff.mp hx₀G _ isOpen_interior hint
  exact hGD q hqG (subset_closure (interior_subset hqi))

/-- **Isakov's topology step.** With `Ω \ D̄₁` and `Ω \ D̄₂` preconnected, if no boundary point of
either inclusion is exposed (in the closure of the outer component and outside the other
closure), the closures coincide. -/
theorem isakov_closure_eq {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hD₁Ω : D₁ ⊆ Ω)
    (hD₂Ω : D₂ ⊆ Ω) (hc₁ : IsPreconnected (Ω \ closure D₁))
    (hc₂ : IsPreconnected (Ω \ closure D₂)) (hp : p ∈ Ω \ (closure D₁ ∪ closure D₂))
    (hex₁ : ∀ x₀ ∈ frontier D₁, x₀ ∈ closure (outerComp Ω D₁ D₂ p) → x₀ ∈ closure D₂)
    (hex₂ : ∀ x₀ ∈ frontier D₂, x₀ ∈ closure (outerComp Ω D₁ D₂ p) → x₀ ∈ closure D₁) :
    closure D₁ = closure D₂ := by
  have h₁ : D₁ ⊆ closure D₂ := by
    by_contra hn
    obtain ⟨x₀, hf, hG, hn2⟩ := exists_exposed_point hΩ hD₁Ω hc₂ hp hn
    exact hn2 (hex₁ x₀ hf hG)
  have h₂ : D₂ ⊆ closure D₁ := by
    by_contra hn
    have hp' : p ∈ Ω \ (closure D₂ ∪ closure D₁) := by rwa [union_comm]
    obtain ⟨x₀, hf, hG, hn2⟩ := exists_exposed_point hΩ hD₂Ω hc₁ hp' hn
    rw [← outerComp_comm] at hG
    exact hn2 (hex₂ x₀ hf hG)
  exact (closure_minimal h₁ isClosed_closure).antisymm (closure_minimal h₂ isClosed_closure)

/-- For regular open inclusions (`interior (closure D) = D`, e.g. Lipschitz domains), equal
closures give equal inclusions. -/
theorem isakov_eq_of_regular {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hD₁Ω : D₁ ⊆ Ω)
    (hD₂Ω : D₂ ⊆ Ω) (hr₁ : interior (closure D₁) = D₁) (hr₂ : interior (closure D₂) = D₂)
    (hc₁ : IsPreconnected (Ω \ closure D₁))
    (hc₂ : IsPreconnected (Ω \ closure D₂)) (hp : p ∈ Ω \ (closure D₁ ∪ closure D₂))
    (hex₁ : ∀ x₀ ∈ frontier D₁, x₀ ∈ closure (outerComp Ω D₁ D₂ p) → x₀ ∈ closure D₂)
    (hex₂ : ∀ x₀ ∈ frontier D₂, x₀ ∈ closure (outerComp Ω D₁ D₂ p) → x₀ ∈ closure D₁) :
    D₁ = D₂ := by
  rw [← hr₁, ← hr₂, isakov_closure_eq hΩ hD₁Ω hD₂Ω hc₁ hc₂ hp hex₁ hex₂]

/-- The open shell `{r₁ < |x| < r₂}` of `ℝ³` (`0 ≤ r₁`) is preconnected. -/
theorem isPreconnected_shell {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) :
    IsPreconnected (ball (0 : R3) r₂ \ closedBall 0 r₁) := by
  have hrank : 1 < Module.rank ℝ R3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num
  have himg : ball (0 : R3) r₂ \ closedBall 0 r₁ =
      (fun q : R3 × ℝ => q.2 • q.1) '' (sphere (0 : R3) 1 ×ˢ Ioo r₁ r₂) := by
    ext x
    simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image,
      mem_prod, mem_sphere_zero_iff_norm, mem_Ioo, Prod.exists]
    constructor
    · rintro ⟨h2, h1⟩
      have hx : 0 < ‖x‖ := h0.trans_lt h1
      refine ⟨‖x‖⁻¹ • x, ‖x‖, ⟨?_, h1, h2⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']
      · rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
    · rintro ⟨v, r, ⟨hv, h1, h2⟩, rfl⟩
      have hr : 0 ≤ r := h0.trans h1.le
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
      exact ⟨h2, h1⟩
  rw [himg]
  exact ((isPreconnected_sphere hrank 0 1).prod isPreconnected_Ioo).image _
    (continuous_snd.smul continuous_fst).continuousOn

/-- **Witness (the exposed-point step is not vacuous):** for `D₁ = B(0, 2)`, `D₂ = B(0, 1)` in
`Ω = B(0, 3)`, every hypothesis of `exists_exposed_point` holds (in particular `Ω \ D̄₂` is a
connected shell), so it produces an exposed point of `∂D₁` outside `D̄₂`. -/
theorem exists_exposed_point_ball {u : R3} (hu : ‖u‖ = 1) :
    ∃ x₀ ∈ frontier (ball (0 : R3) 2),
      x₀ ∈ closure (outerComp (ball 0 3) (ball 0 2) (ball 0 1) ((5 / 2 : ℝ) • u)) ∧
      x₀ ∉ closure (ball (0 : R3) 1) := by
  have hcl : ∀ r : ℝ, r ≠ 0 → closure (ball (0 : R3) r) = closedBall 0 r :=
    fun r hr => closure_ball 0 hr
  have hn : ∀ c : ℝ, 0 ≤ c → ‖c • u‖ = c := fun c hc => by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hc]
  refine exists_exposed_point isOpen_ball (ball_subset_ball (by norm_num)) ?_ ?_ ?_
  · rw [hcl 1 one_ne_zero]; exact isPreconnected_shell zero_le_one
  · rw [hcl 1 one_ne_zero, hcl 2 two_ne_zero]
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hn _ (by norm_num)]; norm_num
    · rintro (h | h) <;> rw [mem_closedBall_zero_iff, hn _ (by norm_num)] at h <;> norm_num at h
  · rw [hcl 1 one_ne_zero]
    intro h
    have := h (show (3 / 2 : ℝ) • u ∈ ball (0 : R3) 2 by
      rw [mem_ball_zero_iff, hn _ (by norm_num)]; norm_num)
    rw [mem_closedBall_zero_iff, hn _ (by norm_num)] at this
    norm_num at this

end MathlibExt.Analysis.Scattering.IsakovTopology3D
