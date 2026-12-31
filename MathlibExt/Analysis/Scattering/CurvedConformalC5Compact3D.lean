/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of the `C⁵`-bounded factors in `C⁴`

* `exists_subseq_tendstoUniformly`: a uniformly bounded, uniformly Lipschitz sequence of maps
  `E3 → V` (finite-dimensional `V`) vanishing outside a ball has a uniformly convergent
  subsequence (Arzelà–Ascoli on the closed ball).
* `exists_c4_limit`: the `C⁵`-bounded functions vanishing outside a ball have a subsequence whose
  derivatives of order at most `4` converge uniformly to those of a `C⁴` limit.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped BoundedContinuousFunction ContDiff
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedConformalC5Compact3D

/-- **Arzelà–Ascoli, for maps vanishing outside a ball.** -/
theorem exists_subseq_tendstoUniformly {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {R M K : ℝ} (u : ℕ → E3 → V) (hb : ∀ n x, ‖u n x‖ ≤ M)
    (hL : ∀ n x y, ‖u n x - u n y‖ ≤ K * ‖x - y‖) (h0 : ∀ n x, R < ‖x‖ → u n x = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E3 → V, TendstoUniformly (fun k => u (φ k)) v atTop := by
  classical
  set S : Set E3 := closedBall (0 : E3) R
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hcont : ∀ n, Continuous fun x : S => u n x.1 := by
    intro n
    have hK : ∀ x y : E3, dist (u n x) (u n y) ≤ K * dist x y := fun x y => by
      simpa [dist_eq_norm] using hL n x y
    have hc : Continuous (u n) := by
      refine Metric.continuous_iff.2 fun x ε hε => ?_
      refine ⟨ε / (|K| + 1), by positivity, fun y hy => ?_⟩
      have h1 : 0 < |K| + 1 := by positivity
      calc dist (u n y) (u n x) ≤ K * dist y x := hK y x
        _ ≤ |K| * dist y x := mul_le_mul_of_nonneg_right (le_abs_self K) dist_nonneg
        _ ≤ |K| * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left hy.le (abs_nonneg K)
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ h1]; nlinarith [abs_nonneg K]
    exact hc.comp continuous_subtype_val
  let w : ℕ → S →ᵇ V := fun n => BoundedContinuousFunction.mkOfCompact ⟨_, hcont n⟩
  have hw : ∀ n (x : S), w n x = u n x.1 := fun _ _ => rfl
  set A : Set (S →ᵇ V) := {g | (∀ x : S, ‖g x‖ ≤ M) ∧ ∀ x y : S, dist (g x) (g y) ≤ K * dist x y}
  have hmem : ∀ n, w n ∈ A := fun n =>
    ⟨fun x => hb n x.1, fun x y => by simpa [hw, dist_eq_norm, Subtype.dist_eq] using hL n x.1 y.1⟩
  have hA : IsClosed A := by
    have h1 : IsClosed {g : S →ᵇ V | ∀ x : S, ‖g x‖ ≤ M} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le
        (continuous_norm.comp (BoundedContinuousFunction.lipschitz_eval_const x).continuous)
        continuous_const
    have h2 : IsClosed {g : S →ᵇ V | ∀ x y : S, dist (g x) (g y) ≤ K * dist x y} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le
        ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.dist
          (BoundedContinuousFunction.lipschitz_eval_const y).continuous) continuous_const
    exact h1.inter h2
  have hEq : Equicontinuous ((↑) : A → S → V) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t => K * t) ?_ _ ?_
    · have h : Continuous (fun t : ℝ => K * t) := by fun_prop
      simpa using h.tendsto (0 : ℝ)
    · intro x y g
      exact g.2.2 x y
  have hAc : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ (closedBall (0 : V) M) (isCompact_closedBall _ _) A
      hA (fun g x hg => mem_closedBall_zero_iff.2 (hg.1 x)) hEq
  obtain ⟨wl, -, φ, hφ, htend⟩ := hAc.isSeqCompact hmem
  refine ⟨φ, hφ, fun x => if hx : x ∈ S then wl ⟨x, hx⟩ else 0, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 htend ε hε] with k hk x
  by_cases hx : x ∈ S
  · simp only [hx, dite_true]
    calc dist (wl ⟨x, hx⟩) (u (φ k) x) = dist (wl ⟨x, hx⟩) (w (φ k) ⟨x, hx⟩) := rfl
      _ ≤ dist wl (w (φ k)) := BoundedContinuousFunction.dist_coe_le_dist _
      _ < ε := by rw [dist_comm]; exact hk
  · have hR : R < ‖x‖ := by
      simpa [S, mem_closedBall_zero_iff, not_le] using hx
    simp [hx, h0 _ x hR, hε]

/-- A subsequence of a uniformly convergent sequence converges uniformly. -/
theorem tendstoUniformly_subseq {α β : Type*} [PseudoMetricSpace β] {u : ℕ → α → β} {v : α → β}
    (h : TendstoUniformly u v atTop) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    TendstoUniformly (fun k => u (ψ k)) v atTop := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  exact hψ.tendsto_atTop.eventually (h ε hε)

open CurvedConformalUniformStability3D

/-- The spaces of continuous multilinear maps on `E3` are finite-dimensional. -/
instance finiteDimensional_cmm (j : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j => E3) ℝ) :=
  FiniteDimensional.of_injective
    { toFun := ContinuousMultilinearMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ContinuousMultilinearMap.toMultilinearMap_injective

section Bounded

variable {f : E3 → ℝ} {M R : ℝ}

/-- The derivatives of order at most `4` of a `C⁵`-bounded function are `M`-Lipschitz. -/
theorem C5Bounded.lipschitz (hf : C5Bounded f M) {j : ℕ} (hj : j ≤ 4) (x y : E3) :
    ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j f y‖ ≤ M * ‖x - y‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
    hf.1.differentiable_iteratedFDeriv (by exact_mod_cast (show j < 5 by omega))
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
    (fun z _ => hd z) (fun z _ => by
      rw [norm_fderiv_iteratedFDeriv]; exact hf.2 (j + 1) (by omega) z) convex_univ
    (mem_univ y) (mem_univ x)
  simpa using this

/-- Outside the closed ball of radius `R`, every derivative of a function vanishing for
`R ≤ ‖z‖` vanishes. -/
theorem iteratedFDeriv_eq_zero_of_vanish (h0 : ∀ z, R ≤ ‖z‖ → f z = 0) (j : ℕ) {x : E3}
    (hx : R < ‖x‖) : iteratedFDeriv ℝ j f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have ho : IsOpen {z : E3 | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhds hx] with z hz using h0 z (le_of_lt hz)
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  simp

end Bounded

/-- **Diagonal extraction.** For every `m ≤ 5`, a subsequence along which the derivatives of order
`< m` converge uniformly. -/
theorem exists_subseq_derivs {M R : ℝ} (f : ℕ → E3 → ℝ) (hf : ∀ n, C5Bounded (f n) M)
    (h0 : ∀ n z, R ≤ ‖z‖ → f n z = 0) :
    ∀ m ≤ 5, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j < m,
      ∃ v : E3 → ContinuousMultilinearMap ℝ (fun _ : Fin j => E3) ℝ,
        TendstoUniformly (fun k => iteratedFDeriv ℝ j (f (φ k))) v atTop := by
  intro m hm
  induction m with
  | zero => exact ⟨id, strictMono_id, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨φ, hφ, hv⟩ := ih (by omega)
    obtain ⟨ψ, hψ, w, hw⟩ := exists_subseq_tendstoUniformly (R := R) (M := M) (K := M)
      (fun k => iteratedFDeriv ℝ m (f (φ k))) (fun k x => (hf (φ k)).2 m (by omega) x)
      (fun k x y => C5Bounded.lipschitz (hf (φ k)) (by omega) x y)
      (fun k x hx => iteratedFDeriv_eq_zero_of_vanish (h0 (φ k)) m hx)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨v, hv⟩ := hv j hj
      exact ⟨v, tendstoUniformly_subseq hv hψ⟩
    · exact ⟨w, hw⟩


/-- **Compactness of the `C⁵`-bounded class in `C⁴`.** A sequence of `C⁵`-bounded functions
vanishing for `R ≤ ‖z‖` has a subsequence whose derivatives of order at most `4` converge uniformly
to those of a `C⁴` function, which also vanishes for `R ≤ ‖z‖`. -/
theorem exists_c4_limit {M R : ℝ} (f : ℕ → E3 → ℝ) (hf : ∀ n, C5Bounded (f n) M)
    (h0 : ∀ n z, R ≤ ‖z‖ → f n z = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : E3 → ℝ, ContDiff ℝ 4 F ∧ (∀ z, R ≤ ‖z‖ → F z = 0) ∧
      ∀ j ≤ 4, TendstoUniformly (fun k => iteratedFDeriv ℝ j (f (φ k))) (iteratedFDeriv ℝ j F)
        atTop := by
  obtain ⟨φ, hφ, hv⟩ := exists_subseq_derivs f hf h0 5 le_rfl
  choose! v hv using hv
  set e : ∀ j : ℕ, _ := fun j : ℕ =>
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E3) ℝ
  have hder : ∀ j < 4, ∀ x, HasFDerivAt (v j) (e j (v (j + 1) x)) x := by
    intro j hj x
    have hd : ∀ k, Differentiable ℝ (iteratedFDeriv ℝ j (f (φ k))) := fun k =>
      (hf (φ k)).1.differentiable_iteratedFDeriv (by exact_mod_cast (show j < 5 by omega))
    refine hasFDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun k => iteratedFDeriv ℝ j (f (φ k)))
      (f' := fun k y => e j (iteratedFDeriv ℝ (j + 1) (f (φ k)) y))
      ((e j).lipschitzWith.uniformContinuous.comp_tendstoUniformly (hv (j + 1) (by omega)))
      (fun k y => (hd k y).hasFDerivAt) (fun y => (hv j (by omega)).tendsto_at y) x
  set F : E3 → ℝ := fun x => continuousMultilinearCurryFin0 ℝ E3 ℝ (v 0 x)
  have hid : ∀ j ≤ 4, iteratedFDeriv ℝ j F = v j := by
    intro j hj
    induction j with
    | zero =>
      funext x
      simp [iteratedFDeriv_zero_eq_comp, F]
    | succ j ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih (by omega)]
      funext x
      rw [Function.comp_apply, (hder j (by omega) x).fderiv]
      exact (e j).symm_apply_apply _
  have hcont : ∀ j < 5, Continuous (v j) := fun j hj =>
    (hv j hj).continuous (Eventually.of_forall fun k =>
      (hf (φ k)).1.continuous_iteratedFDeriv (m := j)
        (by exact_mod_cast (show j ≤ 5 by omega))).frequently
  refine ⟨φ, hφ, F, ?_, ?_, fun j hj => by rw [hid j hj]; exact hv j (by omega)⟩
  · change ContDiff ℝ (((4 : ℕ) : ℕ∞) : WithTop ℕ∞) F
    rw [contDiff_iff_continuous_differentiable]
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · have hm' : m ≤ 4 := by exact_mod_cast hm
      rw [hid m hm']; exact hcont m (by omega)
    · have hm' : m < 4 := by exact_mod_cast hm
      rw [hid m hm'.le]; exact fun x => (hder m hm' x).differentiableAt
  · intro z hz
    have hlim := (hv 0 (by omega)).tendsto_at z
    have hzero : ∀ k, iteratedFDeriv ℝ 0 (f (φ k)) z = 0 := fun k => by
      ext m; simp [h0 (φ k) z hz]
    simp only [hzero, tendsto_const_nhds_iff] at hlim
    simp [F, ← hlim]


end MathlibExt.Analysis.Scattering.CurvedConformalC5Compact3D
