/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanSourceSolve3D
public import MathlibExt.Analysis.Scattering.HabermanThm53Uncond3D
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Vanishing across a strictly convex cap for `-Δv + q_a v = 0`, `a ∈ L³`

The potential is `q_a = div a + ‖a‖²` with `a ∈ L³` only, as it arises from a conductivity
`γ ∈ W^{1,3}` (`a = ½ ∇ log γ`). A local solution `v` that vanishes near a boundary point `x₀` of a
ball *outside* that ball also vanishes in a full neighbourhood of `x₀`.

The proof is by duality. For a test function `g` supported above the level `s` of a direction `e`,
the adjoint equation `-Δw + q_a w = g` has solutions of size `e^{τ(⟪e, x⟫ - m)}`, `m > s`, along a
sequence `τ → ∞` with directions close to `e` (Haberman's averaged estimate, `HabermanGoodFrames`,
and `exists_habSource_solution`). Green's identity with a cutoff `χ` turns `∫ g χ v` into an
integral over `supp ∇χ ∩ supp v`, which lies below the level `s`, so it tends to `0`.

This is one step of a unique continuation argument, not unique continuation itself: the zero set
must be the *outside* of a ball near `x₀`.

## Main results (0 hypotheses)

* `cutoff_vanish`: the general statement with a cutoff and a level.
* `vanish_across_sphere`: the statement for the outside of a ball.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanCapVanishing3D

open MeasureTheory Filter Topology Metric Set Real
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
open MathlibExt.Analysis.Scattering.HabermanLocalSource3D
open MathlibExt.Analysis.Scattering.HabermanSourceSolve3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Every unit vector is the real direction of a frame. -/
theorem exists_habFrame {e : R3} (he : ‖e‖ = 1) : ∃ F : HabFrame, F.e1 = e := by
  have hne : (ℝ ∙ e)ᗮ ≠ ⊥ := by
    intro h
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [h, finrank_bot, finrank_span_singleton (by rintro rfl; simp at he), finrank_euclideanSpace,
      Fintype.card_fin] at h1
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  refine ⟨⟨e, ‖y‖⁻¹ • y, he, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], ?_⟩, rfl⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy, mul_zero]

/-- `τ² e^{-cτ} → 0` along any sequence `τ ≥ n`: a quantity bounded by it for arbitrarily large
`τ` is `0`. -/
theorem eq_zero_of_decay {X C c : ℝ} (hc : 0 < c)
    (h : ∀ M : ℝ, ∃ τ, M ≤ τ ∧ |X| ≤ C * (τ ^ 2 * Real.exp (-(c * τ)))) : X = 0 := by
  have hT : Tendsto (fun τ : ℝ => C * (τ ^ 2 * Real.exp (-(c * τ)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hc)
    have h2 := (h1.const_mul (C * (c ^ 2)⁻¹))
    rw [mul_zero] at h2
    refine h2.congr fun τ => ?_
    simp only [Function.comp_apply, id]
    field_simp
  by_contra hX
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds (abs_pos.mpr hX)))
  obtain ⟨τ, hτ, hle⟩ := h M
  exact absurd (hM τ hτ) (not_lt.mpr hle)

/-- A weak gradient vanishes a.e. on an open set where the function does. -/
theorem weakGrad_ae_zero {v : R3 → ℝ} {dv : R3 → R3} (hw : HasWeakGrad v dv)
    (hdv : LocallyIntegrable dv volume) {O : Set R3} (hO : IsOpen O)
    (hv : ∀ᵐ x ∂volume, x ∈ O → v x = 0) : ∀ᵐ x ∂volume, x ∈ O → dv x = 0 := by
  have key : ∀ j : Fin 3, ∀ᵐ x ∂volume, x ∈ O → dv x j = 0 := fun j => by
    set e : R3 := EuclideanSpace.single j 1
    have hj : ∀ x, dv x j = inner ℝ (dv x) e := fun x => by
      rw [EuclideanSpace.inner_single_right]; simp
    have hli : LocallyIntegrable (fun x => dv x j) volume := by
      rw [locallyIntegrable_iff] at hdv ⊢
      intro K hK
      refine ((innerSL ℝ e).integrable_comp (hdv K hK)).congr (Eventually.of_forall fun x => ?_)
      change inner ℝ e (dv x) = dv x j
      rw [hj, real_inner_comm]
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hli.locallyIntegrableOn O)
      fun g hg hgc hgO => ?_
    have h1 := hw g hg hgc e
    have h0 : ∫ x, v x * fderiv ℝ g x e = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv] with x hx
      by_cases hxO : x ∈ O
      · simp [hx hxO]
      · have hn : x ∉ tsupport g := fun h => hxO (hgO h)
        have : fderiv ℝ g x = 0 := by
          by_contra h'
          exact hn (support_fderiv_subset ℝ h')
        simp [this]
    rw [h0, eq_comm, neg_eq_zero] at h1
    rw [← h1]
    congr 1; funext x; rw [hj, smul_eq_mul, mul_comm]
  filter_upwards [ae_all_iff.mpr key] with x hx hxO
  ext j; simpa using hx j hxO

/-- **Vanishing above a level.** Let `v` solve `-Δv + q_a v = 0` weakly in the open set `G`, with
`a ∈ L³` compactly supported, and let `χ` be a cutoff with support in `G`. If on `supp ∇χ` the
solution only lives where `⟪e, x⟫ ≤ s`, then `χ v = 0` a.e. where `⟪e, x⟫ > s`. -/
theorem cutoff_vanish {G : Set R3} (hG : IsOpen G) {a : R3 → R3} (ham : Measurable a)
    (ha3 : MemLp a 3 volume) (hac : HasCompactSupport a) {v : R3 → ℝ} {dv : R3 → R3}
    (hv : HabLocSol G a (fun _ => 0) v dv) {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχG : tsupport χ ⊆ G) {e : R3} (he : ‖e‖ = 1) {s : ℝ}
    (hs : ∀ᵐ x ∂volume, gradient χ x ≠ 0 → (v x = 0 ∧ dv x = 0) ∨ inner ℝ e x ≤ s) :
    ∀ᵐ x ∂volume, s < inner ℝ e x → χ x * v x = 0 := by
  have hO : IsOpen {x : R3 | s < inner ℝ e x} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hχv : LocallyIntegrable (fun x => χ x * v x) volume :=
    (hv.v2.integrable hχ.continuous hχc).locallyIntegrable.congr
      (Eventually.of_forall fun x => mul_comm _ _)
  refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hχv.locallyIntegrableOn _)
    fun g hg hgc hgO => ?_
  -- integrability of `a`
  obtain ⟨Ra, hRa⟩ := hac.isCompact.isBounded.subset_closedBall (0 : R3)
  have haR : ∀ x, Ra < ‖x‖ → a x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => by
    have := hRa h; rw [mem_closedBall_zero_iff] at this; linarith
  have hKf : volume (closedBall (0 : R3) Ra) ≠ ∞ :=
    (isCompact_closedBall (0 : R3) Ra).measure_lt_top.ne
  have haK : ∀ x, x ∉ closedBall (0 : R3) Ra → a x = 0 := fun x hx =>
    haR x (by simpa using hx)
  have ha2L : MemLp a 2 volume :=
    ha3.mono_exponent_of_measure_support_ne_top haK hKf (by norm_num)
  have ha2 : Integrable fun x => ‖a x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm ha3.aestronglyMeasurable).mp ha2L
  have ha1 : Integrable a := memLp_one_iff_integrable.mp
    (ha3.mono_exponent_of_measure_support_ne_top haK hKf (by norm_num))
  -- a common ball
  obtain ⟨R₁, hR₁⟩ := (hgc.isCompact.union hχc.isCompact).isBounded.subset_closedBall (0 : R3)
  set R := max R₁ 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hgR : ∀ x, R < ‖x‖ → g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => by
    have := hR₁ (Or.inl h); rw [mem_closedBall_zero_iff] at this
    exact absurd (this.trans (le_max_left R₁ 0)) (not_le.mpr hx)
  have hχR : ∀ x, gradient χ x ≠ 0 → ‖x‖ ≤ R := fun x hx => by
    by_contra hn
    refine hx (gradient_of_notMem_tsupport fun h => hn ?_)
    have := hR₁ (Or.inr h); rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_max_left R₁ 0)
  -- the level of `supp g`
  obtain ⟨m, hsm, hm⟩ : ∃ m, s < m ∧ ∀ x, g x ≠ 0 → m ≤ inner ℝ e x := by
    rcases (tsupport g).eq_empty_or_nonempty with h0 | h0
    · exact ⟨s + 1, by linarith, fun x hx => by
        have := subset_tsupport g hx; rw [h0] at this; exact this.elim⟩
    · obtain ⟨y, hy, hmin⟩ := hgc.isCompact.exists_isMinOn h0
        (f := fun x : R3 => inner ℝ e x) (continuous_const.inner continuous_id).continuousOn
      exact ⟨inner ℝ e y, hgO hy, fun x hx => hmin (subset_tsupport g hx)⟩
  obtain ⟨F, hF⟩ := exists_habFrame he
  have hgood := habermanGoodFrames_of_memLp_three ham ham ha3 ha3 haR haR
  obtain ⟨C, ε, hC, hε, hsol⟩ := exists_habSource_solution hac ha1 ha2 ha3 R hg.continuous hgR
  set η := (m - s) / (4 * (R + 1)) with hη
  have hη0 : 0 < η := div_pos (by linarith) (by linarith)
  have hηR : η * R ≤ (m - s) / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  -- the fixed `L²` factor
  set N : R3 → ℝ := fun x => ‖gradient χ x‖ * |v x| + ‖‖gradient χ x‖ • dv x‖ with hN
  have hgc' := hasCompactSupport_gradient hχc
  have hgcont := continuous_gradient_of_contDiff hχ
  have hNL : MemLp N 2 volume := by
    refine MemLp.add ?_ (hv.dv2 _ hgcont.norm hgc'.norm).norm
    refine ((hv.v2 _ hgcont.norm hgc'.norm).norm).ae_eq (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_norm]; ring
  have hN0 : ∀ x, 0 ≤ N x := fun x => by positivity
  set K := (eLpNorm N 2 volume).toReal
  have hfin : ∫ x, g x * (χ x * v x) = 0 := by
    refine eq_zero_of_decay (C := C * K) (c := (m - s) / 2) (by linarith) fun M => ?_
    obtain ⟨τ, hτ, U, hU, hsm'⟩ := hgood.good F ε η (max M 1) hε hη0
    have hτ1 : 1 ≤ τ := (le_max_right _ _).trans hτ
    refine ⟨τ, (le_max_left _ _).trans hτ, ?_⟩
    have hdir : ∀ x, ‖x‖ ≤ R → |inner ℝ (F.map U).e1 x - inner ℝ e x| ≤ η * R := fun x hx => by
      change |inner ℝ (U F.e1) x - inner ℝ e x| ≤ _
      rw [← inner_sub_left, hF]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := hU e; rw [he, mul_one] at this
      exact mul_le_mul this hx (norm_nonneg _) hη0.le
    obtain ⟨w, dw, h, hw, hhm, hh0, hhn, hwb⟩ := hsol τ hτ1 (F.map U)
      (hsm' a (Or.inl rfl) _ (Or.inl rfl)).2 (m - η * R) fun x hx => by
        have hxR : ‖x‖ ≤ R := by by_contra hn; exact hx (hgR x (not_le.mp hn))
        have := abs_le.mp (hdir x hxR); have := hm x hx; linarith
    have hGr := habLocSol_green hG hv
      (⟨hw.lv, hw.ldv, hw.v2, hw.dv2, hw.va2, hw.laa, hw.ldva, hw.lva, hw.lf, hw.weak,
        fun φ h1 h2 _ => hw.eq φ h1 h2 (subset_univ _)⟩ : HabLocSol G a g w dw) hχ hχc hχG
      (by simpa using (locallyIntegrable_zero : LocallyIntegrable (fun _ : R3 => (0 : ℝ)) volume))
      ((hv.v2.integrable hg.continuous hgc).locallyIntegrable.congr
        (Eventually.of_forall fun x => mul_comm _ _))
    simp only [zero_mul, integral_zero, zero_sub] at hGr
    rw [← abs_neg, ← hGr]
    set A := Real.exp (τ * (s + η * R))
    have hpt : ∀ᵐ x ∂volume, ‖w x * inner ℝ (dv x) (gradient χ x) -
        v x * inner ℝ (dw x) (gradient χ x)‖ ≤ A * (h x * N x) := by
      filter_upwards [hs] with x hx
      by_cases hgx : gradient χ x = 0
      · simp only [hgx, inner_zero_right, mul_zero, sub_zero, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hh0 x) (hN0 x))
      rcases hx hgx with ⟨h1, h2⟩ | hle
      · simp only [h1, h2, inner_zero_left, mul_zero, zero_mul, sub_zero, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hh0 x) (hN0 x))
      · have hxR := hχR x hgx
        obtain ⟨b1, b2⟩ := hwb x hxR
        have hE : Real.exp (τ * inner ℝ (F.map U).e1 x) ≤ A := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith))
          have := abs_le.mp (hdir x hxR); linarith
        have b1' : |w x| ≤ A * h x := b1.trans (mul_le_mul_of_nonneg_right hE (hh0 x))
        have b2' : ‖dw x‖ ≤ A * h x := b2.trans (mul_le_mul_of_nonneg_right hE (hh0 x))
        have hAh : 0 ≤ A * h x := mul_nonneg (Real.exp_pos _).le (hh0 x)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have c1 : |w x| * ‖(inner ℝ (dv x) (gradient χ x) : ℝ)‖ ≤
            A * h x * (‖dv x‖ * ‖gradient χ x‖) :=
          mul_le_mul b1' (norm_inner_le_norm _ _) (norm_nonneg _) hAh
        have c2 : |v x| * ‖(inner ℝ (dw x) (gradient χ x) : ℝ)‖ ≤
            |v x| * (A * h x * ‖gradient χ x‖) :=
          mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right b2' (norm_nonneg _))) (abs_nonneg _)
        refine (add_le_add c1 c2).trans (le_of_eq ?_)
        simp only [hN, norm_smul, norm_norm]; ring
    -- Cauchy-Schwarz
    have hhL : MemLp h 2 volume := hhn.trans_lt ENNReal.ofReal_lt_top
    have hhN : Integrable (fun x => h x * N x) volume := integrable_mul_of_memLp_two hhL hNL
    have hCS : ∫ x, h x * N x ≤ (eLpNorm h 2 volume).toReal * K := by
      have h1 : ‖(inner ℝ (hNL.toLp N) (hhL.toLp h) : ℝ)‖ ≤ ‖hNL.toLp N‖ * ‖hhL.toLp h‖ :=
        norm_inner_le_norm _ _
      rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp] at h1
      have h2 : ∫ x, inner ℝ ((hNL.toLp N) x) ((hhL.toLp h) x) = ∫ x, h x * N x := by
        refine integral_congr_ae ?_
        filter_upwards [hNL.coeFn_toLp, hhL.coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp
      rw [h2] at h1
      exact (le_abs_self _).trans (h1.trans (le_of_eq (mul_comm _ _)))
    have hhn' : (eLpNorm h 2 volume).toReal ≤ C * τ ^ 2 * Real.exp (-(τ * (m - η * R))) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hhn
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hhN.const_mul A) hpt).trans ?_
    rw [integral_const_mul]
    have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
    calc A * ∫ x, h x * N x
        ≤ A * (C * τ ^ 2 * Real.exp (-(τ * (m - η * R))) * K) :=
          mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_right hhn' hK0))
            (Real.exp_pos _).le
      _ = C * K * (τ ^ 2 * Real.exp (τ * (s + η * R) + -(τ * (m - η * R)))) := by
          rw [Real.exp_add]; ring
      _ ≤ C * K * (τ ^ 2 * Real.exp (-((m - s) / 2 * τ))) := by
          gcongr
          nlinarith
  simpa [smul_eq_mul] using hfin

/-- **Vanishing across a sphere from the outside.** Let `v` solve `-Δv + q_a v = 0` weakly in the
open set `G`, `a ∈ L³` compactly supported, and let `x₀ ∈ G` lie on the sphere of radius `r`
about `p`. If `v = 0` a.e. outside the ball `B(p, r)` near `x₀`, then `v = 0` a.e. near `x₀`. -/
theorem vanish_across_sphere {G : Set R3} (hG : IsOpen G) {a : R3 → R3} (ham : Measurable a)
    (ha3 : MemLp a 3 volume) (hac : HasCompactSupport a) {v : R3 → ℝ} {dv : R3 → R3}
    (hv : HabLocSol G a (fun _ => 0) v dv) {p x₀ : R3} {r : ℝ} (hr : 0 < r)
    (hx₀ : dist x₀ p = r) (hx₀G : x₀ ∈ G) {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ᵐ x ∂volume, x ∈ ball x₀ ρ → r < dist x p → v x = 0) :
    ∃ δ > 0, ∀ᵐ x ∂volume, x ∈ ball x₀ δ → v x = 0 := by
  obtain ⟨σ, hσ, hσG⟩ := Metric.isOpen_iff.1 hG x₀ hx₀G
  set κ := min ρ σ / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκρ : 2 * κ < ρ := by have := min_le_left ρ σ; rw [hκ]; linarith
  have hκσ : 2 * κ < σ := by have := min_le_right ρ σ; rw [hκ]; linarith
  let b : ContDiffBump x₀ := ⟨κ, 2 * κ, hκ0, by linarith⟩
  set e : R3 := r⁻¹ • (x₀ - p) with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm, hx₀,
      inv_mul_cancel₀ hr.ne']
  have hO : IsOpen (ball x₀ ρ ∩ {x | r < dist x p}) :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have hz' : ∀ᵐ x ∂volume, x ∈ ball x₀ ρ ∩ {x | r < dist x p} → v x = 0 :=
    hz.mono fun x hx hx' => hx hx'.1 hx'.2
  have hdz := weakGrad_ae_zero hv.weak hv.ldv hO hz'
  have hbt : tsupport b ⊆ closedBall x₀ (2 * κ) := by rw [b.tsupport_eq]
  set s := inner ℝ e x₀ - κ ^ 2 / (2 * r) with hs_def
  have hmain := cutoff_vanish hG ham ha3 hac hv (χ := b) b.contDiff b.hasCompactSupport
    (hbt.trans ((closedBall_subset_ball hκσ).trans hσG)) he (s := s) (by
      filter_upwards [hz', hdz] with x h1 h2 hgx
      have hxt : x ∈ tsupport b := by
        by_contra hn; exact hgx (gradient_of_notMem_tsupport hn)
      have hx2 : dist x x₀ ≤ 2 * κ := hbt hxt
      have hxρ : x ∈ ball x₀ ρ := mem_ball.mpr (hx2.trans_lt hκρ)
      by_cases hxr : r < dist x p
      · exact Or.inl ⟨h1 ⟨hxρ, hxr⟩, h2 ⟨hxρ, hxr⟩⟩
      right
      have hx1 : κ ≤ dist x x₀ := by
        by_contra hn
        exact hgx (gradient_eq_zero_of_eqOn_one isOpen_ball
          (fun y hy => b.one_of_mem_closedBall (ball_subset_closedBall hy))
          (mem_ball.mpr (not_le.mp hn)))
      have hexp : dist x p ^ 2 = dist x x₀ ^ 2 + 2 * r * (inner ℝ e x - inner ℝ e x₀) + r ^ 2 := by
        have h3 : x - p = (x - x₀) + (x₀ - p) := by abel
        rw [dist_eq_norm, dist_eq_norm, h3, norm_add_sq_real, ← dist_eq_norm x₀ p, hx₀,
          ← inner_sub_right, he_def, real_inner_smul_left, real_inner_comm (x - x₀) (x₀ - p)]
        field_simp
      have h4 : dist x p ^ 2 ≤ r ^ 2 := by
        have := dist_nonneg (x := x) (y := p); nlinarith [not_lt.mp hxr]
      have h5 : κ ^ 2 ≤ dist x x₀ ^ 2 := by nlinarith
      rw [hs_def, le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
      nlinarith)
  refine ⟨min κ (κ ^ 2 / (2 * r)), by positivity, ?_⟩
  filter_upwards [hmain] with x hx hxδ
  rw [mem_ball, lt_min_iff] at hxδ
  have h1 : b x = 1 := b.one_of_mem_closedBall (mem_closedBall.mpr hxδ.1.le)
  have h2 : s < inner ℝ e x := by
    have h3 : |inner ℝ e (x - x₀)| ≤ dist x x₀ := by
      refine (abs_real_inner_le_norm _ _).trans ?_; rw [he, one_mul, dist_eq_norm]
    rw [inner_sub_right] at h3
    have := (abs_le.mp h3).1
    rw [hs_def]; linarith [hxδ.2]
  have := hx h2
  rwa [h1, one_mul] at this

end MathlibExt.Analysis.Scattering.HabermanCapVanishing3D
