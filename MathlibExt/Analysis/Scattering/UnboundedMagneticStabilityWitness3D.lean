/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Unbounded magnetic stability (Theorem A): the class `HabMagClass` is non-empty

`habMagClass_zero`: the zero potential lies in `HabMagClass ε₀ s t M` for all parameters.
The only non-trivial clause is (H0), that `0` is not a Dirichlet eigenvalue of `−Δ` on `B`:

1. energy: testing with `conj u ∈ H¹₀(B)` gives `∫_B |∇u|² = 0`, so `∇u = 0` on `B`;
2. off the closed ball `u = 0`, so `∇u = 0` there; the sphere is null, so `∇u = 0` a.e.;
3. translation: `s ↦ ∫ u(x) ψ(x + s e₀)` has derivative `−∫ ∂₀u ψ(· + s e₀) = 0`, and vanishes
   for large `s`, so `∫ u ψ = 0` for every test `ψ`, hence `u = 0` a.e.
-/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal ComplexConjugate ContDiff

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-- The zero potential. -/
def magPotZero : MagPot := ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩

theorem slobNorm_zero (s : ℝ) : slobNorm s (fun _ => (0 : ℂ)) = 0 := by
  simp [slobNorm]

theorem isTest_conj {φ : R3 → ℂ} (hφ : IsTest φ) : IsTest (fun x => conj (φ x)) :=
  ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ.1,
    hφ.2.comp_left (by simp)⟩

theorem pd_conj {φ : R3 → ℂ} (hφ : IsTest φ) (j : Fin 3) (x : R3) :
    pd j (fun x => conj (φ x)) x = conj (pd j φ x) := by
  have hd : DifferentiableAt ℝ φ x := (hφ.1.differentiable (by simp)) x
  have := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := φ x)).comp x hd.hasFDerivAt
  simp only [pd]
  exact congrArg (fun L => L (EuclideanSpace.single j 1)) this.fderiv

theorem IsH10B.conj {w : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (h : IsH10B w G) :
    IsH10B (fun x => conj (w x)) (fun j x => conj (G j x)) := by
  have hc : ∀ {p : ℝ≥0∞} {f : R3 → ℂ}, MemLp f p volume → MemLp (fun x => conj (f x)) p volume :=
    fun hf => Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf
  have h2 := h.1; have h6 := h.2.1; have hG := h.2.2.1; have hw := h.2.2.2.1; have hs := h.2.2.2.2
  refine ⟨hc h2, hc h6, fun j => hc (hG j), fun φ hφ j => ?_, hs.mono fun x hx hx' => by
    simp [hx hx']⟩
  have key := hw _ (isTest_conj hφ) j
  simp only [pd_conj hφ] at key
  have := congrArg (starRingEnd ℂ) key
  rw [← integral_conj, map_neg, ← integral_conj] at this
  simpa using this

theorem magIntegrand_zero (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand magPotZero u G (fun x => conj (u x)) (fun j x => conj (G j x)) x =
      ((∑ j, ‖G j x‖ ^ 2 : ℝ) : ℂ) := by
  simp [magIntegrand, magPotZero, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Energy: for the zero potential a solution in `H¹₀(B)` has zero gradient on `B`. -/
theorem grad_eq_zero_on_ball {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (h0 : IsH10B u G)
    (hs : IsMagSolB magPotZero u G) (j : Fin 3) : ∀ᵐ x ∂μB, G j x = 0 := by
  have hE := hs.2 _ _ h0.conj
  simp only [magForm, magIntegrand_zero] at hE
  rw [integral_complex_ofReal] at hE
  have hint : ∀ i, Integrable (fun x => ‖G i x‖ ^ 2) μB := fun i => by
    have hm : MemLp (G i) 2 μB := (h0.2.2.1 i).restrict _
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have h0' : ∫ x, (∑ i, ‖G i x‖ ^ 2) ∂μB = 0 := by exact_mod_cast hE
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity)
    (integrable_finsetSum _ fun i _ => hint i)).1 h0'
  filter_upwards [hae] with x hx
  have hx' : ∑ i, ‖G i x‖ ^ 2 = 0 := hx
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hx' j (by simp)
  simpa using this

theorem isTest_ofReal {g : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    IsTest (fun x => (g x : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp hg, hc.comp_left Complex.ofReal_zero⟩

/-- An `H¹₀(B)` function has zero weak gradient off the closed ball. -/
theorem IsH10B.grad_eq_zero_off {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (h0 : IsH10B u G) (j : Fin 3) :
    ∀ᵐ x ∂volume, x ∈ (closedBall (0 : R3) 1)ᶜ → G j x = 0 := by
  refine isClosed_closedBall.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((h0.2.2.1 j).locallyIntegrable (by norm_num)).locallyIntegrableOn _) fun g hg hc hsub => ?_
  have key := h0.2.2.2.1 _ (isTest_ofReal hg hc) j
  have h1 : ∫ x, u x * pd j (fun x => (g x : ℂ)) x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0.2.2.2.2] with x hx
    by_cases hxb : x ∈ ball (0 : R3) 1
    · have hxt : x ∉ tsupport (fun x => (g x : ℂ)) := fun ht =>
        hsub (tsupport_comp_subset (g := Complex.ofReal) (by simp) g ht)
          (ball_subset_closedBall hxb)
      have : fderiv ℝ (fun x => (g x : ℂ)) x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hxt
      simp [pd, this]
    · simp [hx hxb]
  rw [h1, eq_comm, neg_eq_zero] at key
  simpa [Complex.real_smul, mul_comm] using key

/-- For the zero potential a solution in `H¹₀(B)` has zero weak gradient on all of `ℝ³`. -/
theorem grad_eq_zero {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (h0 : IsH10B u G)
    (hs : IsMagSolB magPotZero u G) (j : Fin 3) : ∀ᵐ x ∂volume, G j x = 0 := by
  have hB := (ae_restrict_iff' measurableSet_ball).1 (grad_eq_zero_on_ball h0 hs j)
  have hS : ∀ᵐ x ∂(volume : Measure R3), x ∉ sphere (0 : R3) 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere _ _ _)
  filter_upwards [hB, hS, h0.grad_eq_zero_off j] with x h1 h2 h3
  by_cases hb : x ∈ ball (0 : R3) 1
  · exact h1 hb
  · apply h3
    intro hc
    exact h2 (by
      rw [mem_sphere]; rw [mem_closedBall] at hc; rw [mem_ball, not_lt] at hb; linarith)

theorem IsH10B.integrable {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (h0 : IsH10B u G) :
    Integrable u volume := by
  have hB : Integrable u μB := (h0.1.restrict _).integrable (by norm_num)
  have hI : Integrable ((ball (0 : R3) 1).indicator u) volume :=
    (integrable_indicator_iff measurableSet_ball).2 hB
  refine hI.congr ?_
  filter_upwards [h0.2.2.2.2] with x hx
  by_cases hb : x ∈ ball (0 : R3) 1
  · simp [Set.indicator_of_mem hb]
  · simp [Set.indicator_of_notMem hb, hx hb]

/-- **Zero weak gradient and support in `B` give zero** (translation argument along `e₀`). -/
theorem IsH10B.integral_mul_test_eq_zero {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (h0 : IsH10B u G)
    (hG : ∀ j, ∀ᵐ x ∂volume, G j x = 0) {ψ : R3 → ℂ} (hψ : IsTest ψ) :
    ∫ x, u x * ψ x = 0 := by
  set e : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hu := h0.integrable
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hpc : Continuous (pd 0 ψ) := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hps : HasCompactSupport (pd 0 ψ) := hψ.2.fderiv_apply (𝕜 := ℝ) _
  obtain ⟨C, hC⟩ := hpc.bounded_above_of_compact_support hps
  obtain ⟨C', hC'⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  let Fi : ℝ → ℂ := fun s => ∫ x, u x * ψ (x + s • e)
  have htr : ∀ s : ℝ, IsTest (fun y => ψ (y + s • e)) := fun s =>
    ⟨hψ.1.comp (contDiff_id.add contDiff_const), hψ.2.comp_homeomorph (Homeomorph.addRight (s • e))⟩
  have hpdtr : ∀ (s : ℝ) (x : R3), pd 0 (fun y => ψ (y + s • e)) x = pd 0 ψ (x + s • e) := by
    intro s x; simp only [pd]; rw [fderiv_comp_add_right]
  have hder : ∀ s : ℝ, HasDerivAt Fi 0 s := by
    intro s
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s)
      (F := fun s x => u x * ψ (x + s • e)) (F' := fun s x => u x * pd 0 ψ (x + s • e))
      (bound := fun x => ‖u x‖ * C) (Filter.univ_mem)
      (Filter.Eventually.of_forall fun s' =>
        hu.aestronglyMeasurable.mul (htr s').1.continuous.aestronglyMeasurable)
      (hu.mul_bdd (htr s).1.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hC' _))
      (hu.aestronglyMeasurable.mul
        (show Continuous fun x => pd 0 ψ (x + s • e) from
          hpc.comp (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x s' _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
      (hu.norm.mul_const C)
      (Filter.Eventually.of_forall fun x s' _ => by
        have h1 : HasDerivAt (fun t : ℝ => x + t • e) e s' := by
          simpa using ((hasDerivAt_id s').smul_const e).const_add x
        have h2 := ((hψd (x + s' • e)).hasFDerivAt.comp_hasDerivAt s' h1).const_mul (u x)
        simpa [pd] using h2)
    have hz : ∫ x, u x * pd 0 ψ (x + s • e) = 0 := by
      have := h0.2.2.2.1 _ (htr s) 0
      simp only [hpdtr] at this
      rw [this, neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hG 0] with x hx
      simp [hx]
    rw [← hz]; exact hmain.2
  have hconst : ∀ s, Fi 0 = Fi s := fun s =>
    is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt) (fun t => (hder t).deriv) 0 s
  obtain ⟨R, hR⟩ := hψ.2.isCompact.isBounded.subset_closedBall (0 : R3)
  have hfar : Fi (|R| + 2) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0.2.2.2.2] with x hx
    by_cases hb : x ∈ ball (0 : R3) 1
    · have hn : ‖(|R| + 2) • e‖ = |R| + 2 := by
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
      have hxn : ‖x‖ < 1 := by simpa using hb
      have htri : ‖(|R| + 2) • e‖ ≤ ‖x + (|R| + 2) • e‖ + ‖x‖ := by
        have := norm_sub_le (x + (|R| + 2) • e) x
        simpa using this
      have hnot : x + (|R| + 2) • e ∉ tsupport ψ := fun ht => by
        have := hR ht
        rw [mem_closedBall, dist_zero_right] at this
        have := le_abs_self R
        linarith
      simp [image_eq_zero_of_notMem_tsupport hnot]
    · simp [hx hb]
  have := hconst (|R| + 2)
  rw [hfar] at this
  simpa [Fi] using this

/-- **(H0) for the zero potential**: `0` is not a Dirichlet eigenvalue of `−Δ` on `B`. -/
theorem IsH10B.eq_zero_of_isMagSolB_zero {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (h0 : IsH10B u G)
    (hs : IsMagSolB magPotZero u G) : u =ᵐ[volume] 0 :=
  ae_eq_zero_of_integral_contDiff_smul_eq_zero (h0.1.locallyIntegrable (by norm_num))
    fun g hg hc => by
      have := h0.integral_mul_test_eq_zero (grad_eq_zero h0 hs) (isTest_ofReal hg hc)
      simpa [Complex.real_smul, mul_comm] using this

/-- **The class is non-empty**: the zero potential lies in `HabMagClass ε₀ s t M` for every
`ε₀, s, t, M`. -/
theorem habMagClass_zero (ε₀ s t M : ℝ) :
    HabMagClass ε₀ s t M magPotZero := by
  refine ⟨fun _ => MemLp.zero, fun _ => Filter.Eventually.of_forall fun _ _ => rfl, ?_,
    MemLp.zero, fun _ => MemLp.zero, Filter.Eventually.of_forall fun _ _ => rfl,
    fun _ => Filter.Eventually.of_forall fun _ _ => rfl, ?_,
    fun φ _ _ => by simp [qDist, magPotZero],
    fun u Gu h0 hs => h0.eq_zero_of_isMagSolB_zero hs⟩
  · simp [magPotZero, slobNorm_zero]
  · simp [magPotZero, slobNorm_zero]

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
