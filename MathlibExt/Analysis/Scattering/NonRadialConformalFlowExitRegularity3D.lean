/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# Non-Radial 3D Conformal `C¹` Flow Dependence, Morawetz Non-Trapping & `C¹` Exit-Time Regularity

Advances the non-radial nonlinear 3D conformal boundary rigidity stack on `B_R ⊂ ℝ³`
(**Barrier Track B / `B2e-exit`**, stacked cleanly on `NonRadialConformalLiouvilleSantalo3D`
`#1507` `B2d-santalo`), discharging `C¹` flow dependence on initial data, `hX_d` in `#1507`,
arbitrary-amplitude global non-trapping, strict geodesic convexity of `S²_R`, strict exit
transversality, and `C¹` regularity of the non-radial boundary exit time `τ₁(x, p)`:

1. **Section 1 — Global Linear Variational ODE Existence & `C¹` Flow Dependence on Initial Data:**
   - `exists_linear_variational_ode_solution`: global-in-time existence on ANY interval `[a, b]`
     of the operator-valued variational ODE `J a = id`, `J'(t) = A t ∘L J t` for any continuous
     `A : ℝ → (E →L[ℝ] E)` on a Banach space `E`, proved via fixed-step Picard–Lindelöf chaining.
   - `ode_flow_hasFDerivAt_of_variational_ode`: proves `HasFDerivAt (fun q => Φ q t) (J t) q₀`
     via the Mean Value Theorem (`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`) and
     Grönwall's inequality (`norm_le_gronwallBound_of_norm_deriv_right_le`).
   - `ode_flow_hasFDerivAt_joint`: joint space-time Fréchet differentiability of `(q, t) ↦ Φ q t`.

2. **Section 2 — Explicit `C²` Conformal Hamiltonian Jacobian `DX_{H₁}` & End-to-End `C¹`
   Liouville Flow:**
   - `conformalHamiltonianJacobian` and `conformalHamiltonianVF_hasFDerivAt`: explicit closed-form
     Fréchet derivative `DX_{H₁}(x, p)` for every `C²` positive conformal factor `λ > 0`,
     discharging `hX_d` in `#1507`.
   - `nonradial_conformal_hamiltonian_flow_C1_and_liouville_3D`: combines `DX_{H₁}`, global
     variational ODE existence, `C¹` flow dependence, and `#1507` to deduce `HasFDerivAt`,
     `LinearMap.det (J q t).toLinearMap = 1`, and `volume ((fun q => Φ q t) '' s) = volume s`
     directly from `C²` regularity of `λ₁`.

3. **Section 3 — Exact Cotangent Morawetz Escape Identity, Arbitrary-Amplitude Global
   Non-Trapping & Strict Geodesic Convexity:**
   - `nonradialHerglotzFactor lam gradLam x := 2 + inner ℝ x (gradLam x) / lam x` (reducing to
     `2 (r n(r))' / n(r)` for radial metrics `λ(x) = n(‖x‖)²`).
   - `conformal_hamiltonian_morawetz_deriv`: exact 3-line cotangent virial identity
     `d/dt ⟨γ(t), p(t)⟩ = H₁(γ(t), p(t)) · (2 + ⟨γ(t), ∇λ₁(γ(t))⟩ / λ₁(γ(t)))`.
   - `nonradial_conformal_nontrapping_time_bound_3D`: under `nonradialHerglotzFactor ≥ c_H > 0`
     (ARBITRARY AMPLITUDE, zero smallness assumption!), proves the universal escape bound
     `T ≤ (2 R / c_H) √(2 Λ_max / E₀)` (`4 R √(Λ_max) / c_H` on the unit coball).
   - `nonradial_conformal_strict_convexity_and_transversal_exit_3D`: proves strict interior
     convexity (`‖γ t‖ < R` on `(0, τ)` — zero internal tangencies), strict outward transversality
     at every boundary exit (`0 < ⟨γ τ, p τ⟩`), and uniqueness of the positive exit time `τ`.

4. **Section 4 — Continuity & `C¹` Fréchet Differentiability of the Non-Radial Exit Time:**
   - `exists_unique_transversal_exitTime_near`: local existence, uniqueness, and continuity of the
     boundary crossing time `τ(q)` near any strictly transversal exit `(q₀, τ₀)`.
   - `transversal_exitTime_hasFDerivAt`: elementary proof of `HasFDerivAt τ Dτ q₀` with exact
     formula `Dτ dq = -⟨x_out, (J₀ dq).1⟩ / ⟨x_out, v_out⟩`.

5. **Section 5 — Concrete Large-Amplitude Strongly Curved 3D Witness (`quadIndex 1 10`):**
   - `quadIndex_conformalHamiltonianVF_hasFDerivAt`: closed-form `DX_{H₀}` for `quadIndex c₀ c₁`.
   - `quadIndex_nonradial_herglotz_convex_3D`: explicit large-amplitude non-radial Herglotz
     convexity (`‖∇f‖ ≤ (2 - c_H)(1 + f)` on `B_1` for `quadIndex 1 10`), global non-trapping time
     bound, and strict exit transversality.
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry Matrix
open scoped NNReal ENNReal
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
open MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D
open MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D

/-! ## Section 1: Global Linear Variational ODE Existence & `C¹` Flow Dependence -/

/-- One-step Picard–Lindelöf existence for a continuous linear operator ODE `U' = A(t) ∘L U` on
`[t₁, t₂]` of step length `t₂ - t₁ ≤ 1 / (2 (M + 1))`. -/
theorem exists_linear_variational_ode_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → (E →L[ℝ] E)} {t₁ t₂ M : ℝ}
    (ht : t₁ ≤ t₂) (hM : 0 ≤ M)
    (hA_c : ContinuousOn A (Icc t₁ t₂))
    (hA_bd : ∀ t ∈ Icc t₁ t₂, ‖A t‖ ≤ M)
    (hstep : t₂ - t₁ ≤ 1 / (2 * (M + 1))) :
    ∃ U : ℝ → (E →L[ℝ] E),
      U t₁ = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt U ((A t).comp (U t)) (Icc t₁ t₂) t := by
  let L_nn : ℝ≥0 := ⟨2 * (M + 1), by positivity⟩
  let K_nn : ℝ≥0 := ⟨M, hM⟩
  let t₀ : Icc t₁ t₂ := ⟨t₁, ⟨le_rfl, ht⟩⟩
  have hpl : IsPicardLindelof (fun t (U : E →L[ℝ] E) => (A t).comp U)
      (tmin := t₁) (tmax := t₂) t₀ (ContinuousLinearMap.id ℝ E) 1 0 L_nn K_nn := {
    lipschitzOnWith := fun t ht_mem => by
      refine LipschitzOnWith.of_dist_le_mul fun U₁ _ U₂ _ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (A t).comp U₁ - (A t).comp U₂ = (A t).comp (U₁ - U₂) := by
        ext v; simp
      rw [hsub]
      calc ‖(A t).comp (U₁ - U₂)‖
          ≤ ‖A t‖ * ‖U₁ - U₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K_nn : ℝ) * ‖U₁ - U₂‖ :=
            mul_le_mul_of_nonneg_right (hA_bd t ht_mem) (norm_nonneg _)
    continuousOn := fun U _ => by
      let compR : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
        (ContinuousLinearMap.compL ℝ E E E).flip U
      exact compR.continuous.comp_continuousOn hA_c
    norm_le := fun t ht_mem U hU => by
      have hU_le : ‖U‖ ≤ 2 := by
        have hdist : ‖U - ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hU
        have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        calc ‖U‖ = ‖(U - ContinuousLinearMap.id ℝ E) + ContinuousLinearMap.id ℝ E‖ := by
              abel_nf
          _ ≤ ‖U - ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add hdist hid
          _ = 2 := by norm_num
      calc ‖(A t).comp U‖ ≤ ‖A t‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * 2 := mul_le_mul (hA_bd t ht_mem) hU_le (norm_nonneg _) hM
        _ ≤ (L_nn : ℝ) := by change M * 2 ≤ 2 * (M + 1); linarith
    mul_max_le := by
      simp only [t₀, sub_self, max_eq_left (sub_nonneg.2 ht), NNReal.coe_one, NNReal.coe_zero,
        sub_zero, L_nn]
      have hpos : 0 < 2 * (M + 1) := by positivity
      calc 2 * (M + 1) * (t₂ - t₁)
          ≤ 2 * (M + 1) * (1 / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_left hstep hpos.le
        _ = 1 := by field_simp [hpos.ne']
  }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Gluing two solutions of the linear operator ODE `J' = A(t) ∘L J` across a junction `c ∈ [a, d]`
via right-multiplication by `J₁ c`. -/
theorem linear_variational_ode_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → (E →L[ℝ] E)} {J₁ U : ℝ → (E →L[ℝ] E)} {a c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d)
    (hJ₁_init : J₁ a = ContinuousLinearMap.id ℝ E)
    (hJ₁_ode : ∀ t ∈ Icc a c, HasDerivWithinAt J₁ ((A t).comp (J₁ t)) (Icc a c) t)
    (hU_init : U c = ContinuousLinearMap.id ℝ E)
    (hU_ode : ∀ t ∈ Icc c d, HasDerivWithinAt U ((A t).comp (U t)) (Icc c d) t) :
    ∃ J : ℝ → (E →L[ℝ] E),
      J a = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc a d, HasDerivWithinAt J ((A t).comp (J t)) (Icc a d) t := by
  let J : ℝ → (E →L[ℝ] E) := fun t => if t ≤ c then J₁ t else (U t).comp (J₁ c)
  have hJ_le : ∀ t, t ≤ c → J t = J₁ t := fun t ht => ite_eq_left ht
  have hJ_ge : ∀ t, c ≤ t → J t = (U t).comp (J₁ c) := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [J, hU_init]
    · exact ite_eq_right (not_le.2 hlt)
  refine ⟨J, by rw [hJ_le a hac, hJ₁_init], fun t ht => ?_⟩
  let compR : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E E E).flip (J₁ c)
  have hright_d : ∀ s ∈ Icc c d,
      HasDerivWithinAt J ((A s).comp (J s)) (Icc c d) s := by
    intro s hs
    have hcomp := compR.hasFDerivAt.comp_hasDerivWithinAt s (hU_ode s hs)
    have hcongr : ∀ u ∈ Icc c d, J u = (compR ∘ U) u := fun u hu => by
      rw [hJ_ge u hu.1]; rfl
    have heq_val : compR ((A s).comp (U s)) = (A s).comp (J s) := by
      rw [hJ_ge s hs.1]
      ext v; rfl
    rw [heq_val] at hcomp
    exact hcomp.congr hcongr (hcongr s hs)
  have hleft_d : ∀ s ∈ Icc a c,
      HasDerivWithinAt J ((A s).comp (J s)) (Icc a c) s := by
    intro s hs
    have hd := hJ₁_ode s hs
    rw [← hJ_le s hs.2] at hd
    exact hd.congr (fun u hu => hJ_le u hu.2) (hJ_le s hs.2)
  rcases lt_trichotomy t c with hlt | heq | hgt
  · have hmem : Icc a c ∈ 𝓝[Icc a d] t :=
      mem_nhdsWithin.2 ⟨Iio c, isOpen_Iio, hlt, fun u hu => ⟨hu.2.1, hu.1.le⟩⟩
    exact (hleft_d t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem
  · rw [heq]
    have hunion : Icc a c ∪ Icc c d = Icc a d := Icc_union_Icc_eq_Icc hac hcd
    rw [← hunion]
    exact (hleft_d c ⟨hac, le_rfl⟩).union (hright_d c ⟨le_rfl, hcd⟩)
  · have hmem : Icc c d ∈ 𝓝[Icc a d] t :=
      mem_nhdsWithin.2 ⟨Ioi c, isOpen_Ioi, hgt, fun u hu => ⟨hu.1.le, hu.2.2⟩⟩
    exact (hright_d t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem

/-- **Global Linear Variational ODE Existence on Arbitrary `[a, b]`:**
For ANY Banach space `E`, ANY interval `[a, b]` (`a ≤ b`), and ANY continuous operator family
`A : ℝ → (E →L[ℝ] E)` on `[a, b]`, there exists a global solution `J : ℝ → (E →L[ℝ] E)` to the
linear variational ODE `J a = id`, `J'(t) = A t ∘L J t` on the ENTIRE interval `[a, b]`. -/
theorem exists_linear_variational_ode_solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → (E →L[ℝ] E)} {a b : ℝ}
    (hab : a ≤ b) (hA_c : ContinuousOn A (Icc a b)) :
    ∃ J : ℝ → (E →L[ℝ] E),
      J a = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt J ((A t).comp (J t)) (Icc a b) t := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_c
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hA_bd : ∀ t ∈ Icc a b, ‖A t‖ ≤ M := fun t ht => (hM₀ t ht).trans (le_max_right _ _)
  let h : ℝ := 1 / (2 * (M + 1))
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hstep_ind : ∀ n : ℕ,
      ∃ J : ℝ → (E →L[ℝ] E),
        J a = ContinuousLinearMap.id ℝ E ∧
        ∀ t ∈ Icc a (min b (a + n * h)),
          HasDerivWithinAt J ((A t).comp (J t)) (Icc a (min b (a + n * h))) t := by
    intro n
    induction n with
    | zero =>
      have hmin : min b (a + (0 : ℕ) * h) = a := by simp [hab]
      rw [hmin]
      refine ⟨fun _ => ContinuousLinearMap.id ℝ E, rfl, fun t ht => ?_⟩
      have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      have hsub : Icc t t = {t} := Icc_self t
      rw [hsub]
      rw [hasDerivWithinAt_iff_isLittleO, nhdsWithin_singleton]
      simp
    | succ k ih =>
      obtain ⟨Jk, hJk_init, hJk_ode⟩ := ih
      let c : ℝ := min b (a + k * h)
      let d : ℝ := min b (a + (k + 1 : ℕ) * h)
      have hac : a ≤ c := le_min hab (by nlinarith [hh_pos])
      have hcd : c ≤ d := min_le_min_left b (by push_cast; nlinarith [hh_pos])
      have hdb : d ≤ b := min_le_left _ _
      have hstep : d - c ≤ h := by
        dsimp only [c, d]
        rcases le_total b (a + k * h) with hbk | hkb
        · rw [min_eq_left hbk, min_eq_left (by push_cast; linarith)]
          linarith
        · rw [min_eq_right hkb]
          have hd_le : min b (a + (k + 1 : ℕ) * h) ≤ a + (k + 1 : ℕ) * h := min_le_right _ _
          push_cast at hd_le ⊢
          linarith
      have hsub_cd : Icc c d ⊆ Icc a b := fun t ht => ⟨hac.trans ht.1, ht.2.trans hdb⟩
      obtain ⟨U, hU_init, hU_ode⟩ := exists_linear_variational_ode_step hcd hM_nn
        (hA_c.mono hsub_cd) (fun t ht => hA_bd t (hsub_cd ht)) hstep
      exact linear_variational_ode_glue hac hcd hJk_init hJk_ode hU_init hU_ode
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / h)
  have hmin_eq : min b (a + N * h) = b := by
    apply min_eq_left
    have hlt := (div_lt_iff₀ hh_pos).1 hN
    linarith
  obtain ⟨J, hJ_init, hJ_ode⟩ := hstep_ind N
  rw [hmin_eq] at hJ_ode
  exact ⟨J, hJ_init, hJ_ode⟩

/-- **CROWN JEWEL 1A — `C¹` Dependence of ODE Flows on Initial Data via Variational ODE:**
If `Φ : E → ℝ → E` solves `Φ q 0 = q` and `(Φ q)'(t) = X (Φ q t)` on `closedBall q₀ r × [0, T]`
with Lipschitz constant `C_lip` in `q`, `X` has Fréchet derivative `DX` continuous along `Φ q₀`,
and `J : ℝ → (E →L[ℝ] E)` solves the variational ODE `J 0 = id`, `J'(t) = DX (Φ q₀ t) ∘L J t`,
then `HasFDerivAt (fun q => Φ q t) (J t) q₀` for every `t ∈ [0, T]`. -/
theorem ode_flow_hasFDerivAt_of_variational_ode {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : E → E} {DX : E → (E →L[ℝ] E)}
    {Φ : E → ℝ → E} {J : ℝ → (E →L[ℝ] E)} {q₀ : E} {r T C_lip M_DX : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) (hClip : 0 ≤ C_lip) (hMDX : 0 ≤ M_DX)
    (hΦ_init : ∀ q ∈ Metric.closedBall q₀ r, Φ q 0 = q)
    (hΦ_ode : ∀ q ∈ Metric.closedBall q₀ r, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (Φ q) (X (Φ q t)) (Icc 0 T) t)
    (hΦ_lip : ∀ q ∈ Metric.closedBall q₀ r, ∀ t ∈ Icc (0 : ℝ) T,
      ‖Φ q t - Φ q₀ t‖ ≤ C_lip * ‖q - q₀‖)
    (hJ_init : J 0 = ContinuousLinearMap.id ℝ E)
    (hJ_ode : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt J ((DX (Φ q₀ t)).comp (J t)) (Icc 0 T) t)
    (hDX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖DX (Φ q₀ t)‖ ≤ M_DX)
    (hX_d : ∃ δ₀ > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ z ∈ Metric.closedBall (Φ q₀ t) δ₀,
      HasFDerivAt X (DX z) z)
    (hDX_cont : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ z ∈ Metric.closedBall (Φ q₀ t) δ,
      ‖DX z - DX (Φ q₀ t)‖ ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) T, HasFDerivAt (fun q => Φ q t) (J t) q₀ := by
  obtain ⟨δ₀, hδ₀_pos, hX_d_ball⟩ := hX_d
  intro t ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  let K : ℝ := M_DX + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  let B_gron : ℝ := (Real.exp (K * T) - 1) / K
  have hB_nn : 0 ≤ B_gron :=
    div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK_pos.le hT))) hK_pos.le
  let ε : ℝ := c / (C_lip * B_gron + 1)
  have hε_pos : 0 < ε := div_pos hc_pos (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hDX_eps⟩ := hDX_cont ε hε_pos
  let δ : ℝ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  let ρ : ℝ := min r (δ / (C_lip + 1))
  have hρ_pos : 0 < ρ := lt_min hr (div_pos hδ_pos (by linarith))
  refine Filter.eventually_of_mem (Metric.closedBall_mem_nhds (0 : E) hρ_pos) ?_
  intro h hh
  have hh_norm : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
  have hq_mem : q₀ + h ∈ Metric.closedBall q₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hh_norm.trans (min_le_left _ _)
  have hq₀_mem : q₀ ∈ Metric.closedBall q₀ r := Metric.mem_closedBall_self hr.le
  have hstay : ∀ s ∈ Icc (0 : ℝ) T, Φ (q₀ + h) s ∈ Metric.closedBall (Φ q₀ s) δ := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖Φ (q₀ + h) s - Φ q₀ s‖
        ≤ C_lip * ‖(q₀ + h) - q₀‖ := hΦ_lip (q₀ + h) hq_mem s hs
      _ = C_lip * ‖h‖ := by rw [add_sub_cancel_left]
      _ ≤ C_lip * (δ / (C_lip + 1)) :=
          mul_le_mul_of_nonneg_left (hh_norm.trans (min_le_right _ _)) hClip
      _ ≤ (C_lip + 1) * (δ / (C_lip + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ_pos.le (by linarith))
      _ = δ := by field_simp [(by linarith : C_lip + 1 ≠ 0)]
  let rem : ℝ → E := fun s => Φ (q₀ + h) s - Φ q₀ s - J s h
  have hrem0 : ‖rem 0‖ ≤ 0 := by
    simp [rem, hΦ_init (q₀ + h) hq_mem, hΦ_init q₀ hq₀_mem, hJ_init]
  have hrem_d : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt rem
        (X (Φ (q₀ + h) s) - X (Φ q₀ s) - DX (Φ q₀ s) (J s h)) (Icc 0 T) s := by
    intro s hs
    have h1 := hΦ_ode (q₀ + h) hq_mem s hs
    have h2 := hΦ_ode q₀ hq₀_mem s hs
    have h3 : HasDerivWithinAt (fun u => J u h) (DX (Φ q₀ s) (J s h)) (Icc 0 T) s := by
      have hcomp := (ContinuousLinearMap.apply ℝ E h).hasFDerivAt.comp_hasDerivWithinAt s
        (hJ_ode s hs)
      simpa [Function.comp_def] using hcomp
    exact (h1.sub h2).sub h3
  have hrem_c : ContinuousOn rem (Icc 0 T) := fun s hs => (hrem_d s hs).continuousWithinAt
  have hrem_bd : ∀ s ∈ Ico (0 : ℝ) T,
      ‖X (Φ (q₀ + h) s) - X (Φ q₀ s) - DX (Φ q₀ s) (J s h)‖ ≤
        K * ‖rem s‖ + ε * C_lip * ‖h‖ := by
    intro s hs
    have hs_icc : s ∈ Icc (0 : ℝ) T := Ico_subset_Icc_self hs
    have hsplit : X (Φ (q₀ + h) s) - X (Φ q₀ s) - DX (Φ q₀ s) (J s h) =
        DX (Φ q₀ s) (rem s) +
          (X (Φ (q₀ + h) s) - X (Φ q₀ s) - DX (Φ q₀ s) (Φ (q₀ + h) s - Φ q₀ s)) := by
      dsimp only [rem]
      rw [map_sub, map_sub]
      abel
    rw [hsplit]
    have hmvt :
        ‖X (Φ (q₀ + h) s) - X (Φ q₀ s) - DX (Φ q₀ s) (Φ (q₀ + h) s - Φ q₀ s)‖ ≤
          ε * ‖Φ (q₀ + h) s - Φ q₀ s‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (s := Metric.closedBall (Φ q₀ s) δ)
        (fun z hz => (hX_d_ball s hs_icc z (Metric.closedBall_subset_closedBall
          (min_le_left _ _) hz)).hasFDerivWithinAt)
        (fun z hz => hDX_eps s hs_icc z (Metric.closedBall_subset_closedBall
          (min_le_right _ _) hz))
        (convex_closedBall _ _)
        (Metric.mem_closedBall_self hδ_pos.le)
        (hstay s hs_icc)
    have hlip_s : ‖Φ (q₀ + h) s - Φ q₀ s‖ ≤ C_lip * ‖h‖ := by
      simpa [add_sub_cancel_left] using hΦ_lip (q₀ + h) hq_mem s hs_icc
    calc ‖DX (Φ q₀ s) (rem s) +
            (X (Φ (q₀ + h) s) - X (Φ q₀ s) - DX (Φ q₀ s) (Φ (q₀ + h) s - Φ q₀ s))‖
        ≤ ‖DX (Φ q₀ s) (rem s)‖ +
            ‖X (Φ (q₀ + h) s) - X (Φ q₀ s) - DX (Φ q₀ s) (Φ (q₀ + h) s - Φ q₀ s)‖ :=
          norm_add_le _ _
      _ ≤ ‖DX (Φ q₀ s)‖ * ‖rem s‖ + ε * ‖Φ (q₀ + h) s - Φ q₀ s‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) hmvt
      _ ≤ M_DX * ‖rem s‖ + ε * (C_lip * ‖h‖) :=
          add_le_add (mul_le_mul_of_nonneg_right (hDX_bd s hs_icc) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hlip_s hε_pos.le)
      _ ≤ K * ‖rem s‖ + ε * C_lip * ‖h‖ := by
          dsimp only [K]; nlinarith [norm_nonneg (rem s)]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hrem_c
    (fun s hs => by
      have hnhds : Icc (0 : ℝ) T ∈ 𝓝[Ici s] s :=
        mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hs.2, fun u hu => ⟨hs.1.trans hu.2, hu.1.le⟩⟩
      exact (hrem_d s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hnhds)
    hrem0 hrem_bd t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 hK_pos.ne'] at hgron
  simp only [zero_mul, zero_add] at hgron
  have hexp_le : Real.exp (K * t) - 1 ≤ Real.exp (K * T) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK_pos.le)) 1
  have hbound_le : (ε * C_lip * ‖h‖) / K * (Real.exp (K * t) - 1) ≤ c * ‖h‖ := by
    have hnn_eps : 0 ≤ ε * C_lip * ‖h‖ := by positivity
    calc (ε * C_lip * ‖h‖) / K * (Real.exp (K * t) - 1)
        = (ε * C_lip * ‖h‖) * ((Real.exp (K * t) - 1) / K) := by ring
      _ ≤ (ε * C_lip * ‖h‖) * B_gron :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_le hK_pos.le) hnn_eps
      _ = (c * ((C_lip * B_gron) / (C_lip * B_gron + 1))) * ‖h‖ := by dsimp only [ε]; ring
      _ ≤ (c * 1) * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc_pos.le) (norm_nonneg _)
          rw [div_le_one (by positivity)]
          linarith
      _ = c * ‖h‖ := by ring
  simpa [rem] using hgron.trans hbound_le

/-- Joint space-time Fréchet differentiability of `(q, t) ↦ Φ q t` at `(q₀, t₀)` (`t₀ ∈ Ioo 0 T`),
given `HasFDerivAt (fun q => Φ q t₀) (J t₀) q₀` and continuity of `(q, t) ↦ X (Φ q t)` at
`(q₀, t₀)`. -/
theorem ode_flow_hasFDerivAt_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {Φ : E → ℝ → E} {J₀ : E →L[ℝ] E} {q₀ : E} {r T t₀ : ℝ}
    (hr : 0 < r) (ht₀ : t₀ ∈ Ioo (0 : ℝ) T)
    (hΦ_ode : ∀ q ∈ Metric.closedBall q₀ r, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (Φ q) (X (Φ q t)) (Icc 0 T) t)
    (hΦ_space : HasFDerivAt (fun q => Φ q t₀) J₀ q₀)
    (hX_cont : ContinuousAt (fun z : E × ℝ => X (Φ z.1 z.2)) (q₀, t₀)) :
    let L : (E × ℝ) →L[ℝ] E :=
      J₀.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (X (Φ q₀ t₀))
    HasFDerivAt (fun z : E × ℝ => Φ z.1 z.2) L (q₀, t₀) := by
  intro L
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  have h1 : ∀ᶠ h : E in 𝓝 (0 : E),
      ‖Φ (q₀ + h) t₀ - Φ q₀ t₀ - J₀ h‖ ≤ (c / 2) * ‖h‖ :=
    (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hΦ_space))
      (half_pos hc_pos)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.1 hX_cont (c / 2) (half_pos hc_pos)
  let δ : ℝ := min (min r (min t₀ (T - t₀))) (min δ₁ δ₂)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hr (lt_min ht₀.1 (sub_pos.2 ht₀.2))) (lt_min hδ₁_pos hδ₂_pos)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : E × ℝ) hδ_pos) ?_
  intro v hv
  have hv_norm : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hv1_lt : ‖v.1‖ < δ := (norm_fst_le v).trans_lt hv_norm
  have hv2_lt : |v.2| < δ := by
    simpa [Real.norm_eq_abs] using (norm_snd_le v).trans_lt hv_norm
  have hq_mem : q₀ + v.1 ∈ Metric.closedBall q₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (hv1_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have ht_mem : t₀ + v.2 ∈ Icc (0 : ℝ) T := by
    have hle1 : |v.2| ≤ t₀ :=
      (hv2_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hle2 : |v.2| ≤ T - t₀ :=
      (hv2_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
    rw [abs_le] at hle1 hle2
    exact ⟨by linarith, by linarith⟩
  have hseg : uIcc t₀ (t₀ + v.2) ⊆ Icc (0 : ℝ) T :=
    Set.uIcc_subset_Icc ⟨ht₀.1.le, ht₀.2.le⟩ ht_mem
  have hmvt :
      ‖Φ (q₀ + v.1) (t₀ + v.2) - Φ (q₀ + v.1) t₀ - v.2 • X (Φ q₀ t₀)‖ ≤
        (c / 2) * |v.2| := by
    let g : ℝ → E := fun s => Φ (q₀ + v.1) s - s • X (Φ q₀ t₀)
    have hg_d : ∀ s ∈ uIcc t₀ (t₀ + v.2),
        HasDerivWithinAt g (X (Φ (q₀ + v.1) s) - X (Φ q₀ t₀)) (uIcc t₀ (t₀ + v.2)) s := by
      intro s hs
      have h1d := (hΦ_ode (q₀ + v.1) hq_mem s (hseg hs)).mono hseg
      have h2d : HasDerivWithinAt (fun y : ℝ => y • X (Φ q₀ t₀)) (X (Φ q₀ t₀))
          (uIcc t₀ (t₀ + v.2)) s := by
        simpa using (hasDerivAt_id' s).hasDerivWithinAt.smul_const (X (Φ q₀ t₀))
      exact h1d.fun_sub h2d
    have hg_bd : ∀ s ∈ uIcc t₀ (t₀ + v.2),
        ‖X (Φ (q₀ + v.1) s) - X (Φ q₀ t₀)‖ ≤ c / 2 := by
      intro s hs
      have hs_dist : |s - t₀| < δ₂ := by
        have hle : |s - t₀| ≤ |v.2| := by
          rcases le_total 0 v.2 with hnn | hnp
          · rw [uIcc_of_le (by linarith)] at hs
            rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg hnn]; linarith [hs.2]
          · rw [uIcc_of_ge (by linarith)] at hs
            rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos hnp]; linarith [hs.1]
        exact hle.trans_lt (hv2_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hpair_dist : dist (q₀ + v.1, s) (q₀, t₀) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [dist_eq_norm, add_sub_cancel_left]
          exact hv1_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        · simpa [Real.dist_eq] using hs_dist
      simpa [dist_eq_norm] using (hδ₂ hpair_dist).le
    have hnorm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := g) (f' := fun s => (ContinuousLinearMap.id ℝ ℝ).smulRight
        (X (Φ (q₀ + v.1) s) - X (Φ q₀ t₀)))
      (s := uIcc t₀ (t₀ + v.2))
      (fun s hs => by
        convert (hg_d s hs).hasFDerivWithinAt using 1
        ext; simp)
      (fun s hs => by
        refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hc_pos).le fun a => ?_
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_eq_abs]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bd s hs) (abs_nonneg _))
      (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    have hg_eq : g (t₀ + v.2) - g t₀ =
        Φ (q₀ + v.1) (t₀ + v.2) - Φ (q₀ + v.1) t₀ - v.2 • X (Φ q₀ t₀) := by
      dsimp only [g]
      rw [add_smul]
      abel
    rw [hg_eq, add_sub_cancel_left, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hspace : ‖Φ (q₀ + v.1) t₀ - Φ q₀ t₀ - J₀ v.1‖ ≤ (c / 2) * ‖v.1‖ :=
    hδ₁ (by
      rw [dist_zero_right]
      exact hv1_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsplit : Φ (q₀ + v.1) (t₀ + v.2) - Φ q₀ t₀ - L v =
      (Φ (q₀ + v.1) (t₀ + v.2) - Φ (q₀ + v.1) t₀ - v.2 • X (Φ q₀ t₀)) +
      (Φ (q₀ + v.1) t₀ - Φ q₀ t₀ - J₀ v.1) := by
    simp only [L, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd']
    abel
  calc ‖Φ (q₀ + v.1) (t₀ + v.2) - Φ q₀ t₀ - L v‖
      ≤ ‖Φ (q₀ + v.1) (t₀ + v.2) - Φ (q₀ + v.1) t₀ - v.2 • X (Φ q₀ t₀)‖ +
        ‖Φ (q₀ + v.1) t₀ - Φ q₀ t₀ - J₀ v.1‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ (c / 2) * |v.2| + (c / 2) * ‖v.1‖ := add_le_add hmvt hspace
    _ ≤ (c / 2) * ‖v‖ + (c / 2) * ‖v‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_snd_le v)
            (half_pos hc_pos).le)
          (mul_le_mul_of_nonneg_left (norm_fst_le v) (half_pos hc_pos).le)
    _ = c * ‖v‖ := by ring

/-! ## Section 2: Explicit `C²` Conformal Hamiltonian Jacobian `DX_{H₁}` & End-to-End Liouville -/

/-- Explicit closed-form Fréchet derivative `DX_{H₁}(x, p) : (V × V) →L[ℝ] (V × V)` of the
conformal Hamiltonian vector field `X_{H₁}(x, p) = ((1/λ) p, (‖p‖²/(2λ²)) ∇λ)`. -/
noncomputable def conformalHamiltonianJacobian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (lam : V → ℝ) (gradLam : V → V) (hessLam : V → (V →L[ℝ] V))
    (q : V × V) : (V × V) →L[ℝ] (V × V) :=
  let fst := ContinuousLinearMap.fst ℝ V V
  let snd := ContinuousLinearMap.snd ℝ V V
  let dX₁ : (V × V) →L[ℝ] V :=
    (-((1 / lam q.1 ^ 2) • ((innerSL ℝ (gradLam q.1)).comp fst))).smulRight q.2 +
      (1 / lam q.1) • snd
  let dX₂ : (V × V) →L[ℝ] V :=
    (((1 / lam q.1 ^ 2) • ((innerSL ℝ q.2).comp snd)) -
      ((‖q.2‖ ^ 2 / lam q.1 ^ 3) • ((innerSL ℝ (gradLam q.1)).comp fst))).smulRight (gradLam q.1) +
      (‖q.2‖ ^ 2 / (2 * lam q.1 ^ 2)) • ((hessLam q.1).comp fst)
  dX₁.prod dX₂

/-- **Unconditional `DX_{H₁}` Theorem (Discharges `hX_d` in `#1507` `B2d-santalo`):**
For EVERY `C²` positive conformal factor `λ > 0` (`∇λ = gradLam`, `D(∇λ) = hessLam`),
`conformalHamiltonianVF lam gradLam` is Fréchet differentiable at `(x, p)` with explicit
derivative `conformalHamiltonianJacobian lam gradLam hessLam (x, p)`. -/
theorem conformalHamiltonianVF_hasFDerivAt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {lam : V → ℝ} {gradLam : V → V} {hessLam : V → (V →L[ℝ] V)}
    {q : V × V} (hlam_pos : 0 < lam q.1)
    (hlam_d : HasFDerivAt lam (innerSL ℝ (gradLam q.1)) q.1)
    (hgrad_d : HasFDerivAt gradLam (hessLam q.1) q.1) :
    HasFDerivAt (conformalHamiltonianVF lam gradLam)
      (conformalHamiltonianJacobian lam gradLam hessLam q) q := by
  let fst := ContinuousLinearMap.fst ℝ V V
  let snd := ContinuousLinearMap.snd ℝ V V
  have hlam_q : HasFDerivAt (fun z : V × V => lam z.1) ((innerSL ℝ (gradLam q.1)).comp fst) q :=
    hlam_d.comp q (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V))
  have hgrad_q : HasFDerivAt (fun z : V × V => gradLam z.1) ((hessLam q.1).comp fst) q :=
    hgrad_d.comp q (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V))
  have hinv : HasFDerivAt (fun z : V × V => 1 / lam z.1)
      (-((1 / lam q.1 ^ 2) • ((innerSL ℝ (gradLam q.1)).comp fst))) q := by
    have h : HasFDerivAt (fun z : V × V => (lam z.1)⁻¹)
        ((-(lam q.1 ^ 2)⁻¹) • ((innerSL ℝ (gradLam q.1)).comp fst)) q :=
      (hasDerivAt_inv hlam_pos.ne').comp_hasFDerivAt q hlam_q
    have hfun : (fun z : V × V => (lam z.1)⁻¹) = (fun z : V × V => 1 / lam z.1) := by
      funext z; rw [one_div]
    rw [hfun] at h
    convert h using 1
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      innerSL_apply_apply, smul_eq_mul, fst]
    ring
  have hX₁ : HasFDerivAt (fun z : V × V => (1 / lam z.1) • z.2)
      ((-((1 / lam q.1 ^ 2) • ((innerSL ℝ (gradLam q.1)).comp fst))).smulRight q.2 +
        (1 / lam q.1) • snd) q := by
    have h := hinv.smul (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V))
    convert h using 1
    refine ContinuousLinearMap.ext fun v => ?_
    simp [snd, add_comm]
  have hp2 : HasFDerivAt (fun z : V × V => ‖z.2‖ ^ 2) ((2 : ℝ) • ((innerSL ℝ q.2).comp snd)) q := by
    have h : HasFDerivAt (fun z : V × V => ‖z.2‖ ^ 2)
        (((2 : ℝ) • innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ V V)) q :=
      (hasFDerivAt_norm_sq_real q.2).comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V))
    convert h using 1
    refine ContinuousLinearMap.ext fun v => ?_
    simp [snd]
  have hden : HasFDerivAt (fun z : V × V => 2 * lam z.1 ^ 2)
      ((4 * lam q.1) • ((innerSL ℝ (gradLam q.1)).comp fst)) q := by
    have h := (hlam_q.pow 2).const_mul 2
    convert h using 1
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      innerSL_apply_apply, smul_eq_mul, fst]
    ring
  have hcoef : HasFDerivAt (fun z : V × V => ‖z.2‖ ^ 2 / (2 * lam z.1 ^ 2))
      (((1 / lam q.1 ^ 2) • ((innerSL ℝ q.2).comp snd)) -
        ((‖q.2‖ ^ 2 / lam q.1 ^ 3) • ((innerSL ℝ (gradLam q.1)).comp fst))) q := by
    have hden_ne : 2 * lam q.1 ^ 2 ≠ 0 := by positivity
    have hden_inv : HasFDerivAt (fun z : V × V => (2 * lam z.1 ^ 2)⁻¹)
        ((-((2 * lam q.1 ^ 2) ^ 2)⁻¹) • ((4 * lam q.1) • ((innerSL ℝ (gradLam q.1)).comp fst))) q :=
      (hasDerivAt_inv hden_ne).comp_hasFDerivAt q hden
    have h := hp2.mul hden_inv
    have hfun : ((fun z : V × V => ‖z.2‖ ^ 2) * fun z : V × V => (2 * lam z.1 ^ 2)⁻¹) =
        (fun z : V × V => ‖z.2‖ ^ 2 / (2 * lam z.1 ^ 2)) := by
      funext z; simp [Pi.mul_apply, div_eq_mul_inv]
    rw [hfun] at h
    convert h using 1
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      smul_eq_mul, fst, snd]
    field_simp [hlam_pos.ne']
    ring
  have hX₂ : HasFDerivAt (fun z : V × V => (‖z.2‖ ^ 2 / (2 * lam z.1 ^ 2)) • gradLam z.1)
      ((((1 / lam q.1 ^ 2) • ((innerSL ℝ q.2).comp snd)) -
        ((‖q.2‖ ^ 2 / lam q.1 ^ 3) •
          ((innerSL ℝ (gradLam q.1)).comp fst))).smulRight (gradLam q.1) +
        (‖q.2‖ ^ 2 / (2 * lam q.1 ^ 2)) • ((hessLam q.1).comp fst)) q := by
    have h := hcoef.smul hgrad_q
    convert h using 1
    refine ContinuousLinearMap.ext fun v => ?_
    simp [add_comm]
  exact hX₁.prodMk hX₂

/-- **CROWN JEWEL 1B — End-to-End `C¹` Dependence, `det(DΦ_t) = 1`, & True 6D Liouville Volume
Preservation from `C²` Non-Radial `λ₁`:**
Combines `conformalHamiltonianVF_hasFDerivAt`, `exists_linear_variational_ode_solution`,
`ode_flow_hasFDerivAt_of_variational_ode`, and `#1507` (`B2d-santalo`) to prove that ANY
injective Lipschitz conformal Hamiltonian flow `Φ` for a `C²` positive conformal factor `λ₁` on
an open neighborhood of a measurable set `s ⊆ Phase3D` is Fréchet differentiable with unimodular
Jacobian `LinearMap.det (J q t).toLinearMap = 1` and preserves 6D Lebesgue volume
`volume ((fun q => Φ q t) '' s) = volume s`. -/
theorem nonradial_conformal_hamiltonian_flow_C1_and_liouville_3D
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hessLam : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    {Φ : Phase3D → ℝ → Phase3D} {s : Set Phase3D} {T C_lip : ℝ}
    (hs : MeasurableSet s) (hT : 0 ≤ T) (hClip : 0 ≤ C_lip)
    (hlam_pos : ∀ x, 0 < lam x)
    (hlam_d : ∀ x, HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hgrad_d : ∀ x, HasFDerivAt gradLam (hessLam x) x)
    (hDX_cont : Continuous (conformalHamiltonianJacobian lam gradLam hessLam))
    (hΦ_ball : ∀ q₀ ∈ s, ∃ r > 0,
      (∀ q ∈ Metric.closedBall q₀ r, Φ q 0 = q) ∧
      (∀ q ∈ Metric.closedBall q₀ r, ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (Φ q) (conformalHamiltonianVF lam gradLam (Φ q t)) (Icc 0 T) t) ∧
      (∀ q ∈ Metric.closedBall q₀ r, ∀ t ∈ Icc (0 : ℝ) T,
        ‖Φ q t - Φ q₀ t‖ ≤ C_lip * ‖q - q₀‖))
    (hΦ_inj : ∀ t ∈ Icc (0 : ℝ) T, Set.InjOn (fun q => Φ q t) s) :
    ∃ J : Phase3D → ℝ → (Phase3D →L[ℝ] Phase3D),
      (∀ q ∈ s, ∀ t ∈ Icc (0 : ℝ) T,
        HasFDerivAt (fun p => Φ p t) (J q t) q ∧
        LinearMap.det (J q t).toLinearMap = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T, volume ((fun q => Φ q t) '' s) = volume s) := by
  classical
  have hex : ∀ q₀ ∈ s, ∃ Jq : ℝ → (Phase3D →L[ℝ] Phase3D),
      ∀ t ∈ Icc (0 : ℝ) T,
        HasFDerivAt (fun p => Φ p t) (Jq t) q₀ ∧
        LinearMap.det (Jq t).toLinearMap = 1 := by
    intro q₀ hq₀
    obtain ⟨r, hr, hinit, hode, hlip⟩ := hΦ_ball q₀ hq₀
    have hΦ_c : ContinuousOn (Φ q₀) (Icc 0 T) := fun t ht =>
      (hode q₀ (Metric.mem_closedBall_self hr.le) t ht).continuousWithinAt
    let DX := conformalHamiltonianJacobian lam gradLam hessLam
    have hA_c : ContinuousOn (fun t => DX (Φ q₀ t)) (Icc 0 T) :=
      hDX_cont.comp_continuousOn hΦ_c
    obtain ⟨J, hJ_init, hJ_ode⟩ := exists_linear_variational_ode_solution hT hA_c
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_c
    let M : ℝ := max 0 M₀
    have hDX_unif : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) T,
        ∀ z ∈ Metric.closedBall (Φ q₀ t) δ, ‖DX z - DX (Φ q₀ t)‖ ≤ ε := by
      intro ε hε
      let K : Set Phase3D := Φ q₀ '' Icc 0 T
      have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hΦ_c
      have hopen : ∀ y : Phase3D, ∃ δy > 0,
          ∀ z ∈ Metric.ball y (2 * δy), ‖DX z - DX y‖ < ε / 2 := by
        intro y
        obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.1 hDX_cont.continuousAt (ε / 2)
          (half_pos hε)
        refine ⟨δ' / 2, half_pos hδ', fun z hz => ?_⟩
        rw [Metric.mem_ball, show 2 * (δ' / 2) = δ' by ring] at hz
        simpa [dist_eq_norm] using hball hz
      choose δy hδy_pos hδy_bd using hopen
      obtain ⟨F, _, hF_fin, hF_cov⟩ := hK_comp.elim_finite_subcover_image
        (c := fun y => Metric.ball y (δy y))
        (fun _ _ => Metric.isOpen_ball)
        (fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self (hδy_pos y)))
      let Ffin : Finset Phase3D := hF_fin.toFinset
      have hK_ne : K.Nonempty := ⟨Φ q₀ 0, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
      have hF_ne : Ffin.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        obtain ⟨y₀, hy₀⟩ := hK_ne
        have hcov0 := hF_cov hy₀
        simp only [Set.mem_iUnion, exists_prop] at hcov0
        obtain ⟨y, hyF, _⟩ := hcov0
        have hy_fin : y ∈ Ffin := hF_fin.mem_toFinset.2 hyF
        rw [hempty] at hy_fin
        exact Finset.notMem_empty y hy_fin
      let S := Ffin.image δy
      have hS_ne : S.Nonempty := hF_ne.image _
      let m := S.min' hS_ne
      have hm_pos : 0 < m := by
        obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.1 (Finset.min'_mem S hS_ne)
        dsimp only [m]
        rw [← hy_eq]
        exact hδy_pos y
      refine ⟨m / 2, half_pos hm_pos, fun t ht z hz => ?_⟩
      have hmemK : Φ q₀ t ∈ K := ⟨t, ht, rfl⟩
      have hcov := hF_cov hmemK
      simp only [Set.mem_iUnion, exists_prop] at hcov
      obtain ⟨y, hyF, hy_ball⟩ := hcov
      have hm_le : m ≤ δy y :=
        Finset.min'_le S _ (Finset.mem_image.2 ⟨y, hF_fin.mem_toFinset.2 hyF, rfl⟩)
      have h1 : ‖DX (Φ q₀ t) - DX y‖ < ε / 2 :=
        hδy_bd y (Φ q₀ t) (Metric.ball_subset_ball (by linarith [hδy_pos y]) hy_ball)
      have hz_ball : z ∈ Metric.ball y (2 * δy y) := by
        rw [Metric.mem_ball] at hy_ball ⊢
        rw [Metric.mem_closedBall] at hz
        calc dist z y ≤ dist z (Φ q₀ t) + dist (Φ q₀ t) y := dist_triangle _ _ _
          _ < m / 2 + δy y := add_lt_add_of_le_of_lt hz hy_ball
          _ < 2 * δy y := by linarith [hm_le, hm_pos]
      have h2 : ‖DX z - DX y‖ < ε / 2 := hδy_bd y z hz_ball
      calc ‖DX z - DX (Φ q₀ t)‖
          = ‖(DX z - DX y) - (DX (Φ q₀ t) - DX y)‖ := by abel_nf
        _ ≤ ‖DX z - DX y‖ + ‖DX (Φ q₀ t) - DX y‖ := norm_sub_le _ _
        _ ≤ ε := by linarith
    have hfd := ode_flow_hasFDerivAt_of_variational_ode hr hT hClip (le_max_left 0 M₀)
      hinit hode hlip hJ_init hJ_ode (fun t ht => (hM₀ t ht).trans (le_max_right _ _))
      ⟨1, one_pos, fun t _ z _ => conformalHamiltonianVF_hasFDerivAt (hlam_pos z.1)
        (hlam_d z.1) (hgrad_d z.1)⟩
      hDX_unif
    have hdet := conformal_hamiltonian_flow_det_eq_one_3D hT
      (fun t _ => hlam_pos (Φ q₀ t).1)
      (fun t _ => hlam_d (Φ q₀ t).1)
      (fun t _ => conformalHamiltonianVF_hasFDerivAt (hlam_pos (Φ q₀ t).1)
        (hlam_d (Φ q₀ t).1) (hgrad_d (Φ q₀ t).1))
      hJ_init hJ_ode
    exact ⟨J, fun t ht => ⟨hfd t ht, (hdet t ht).1⟩⟩
  let J : Phase3D → ℝ → (Phase3D →L[ℝ] Phase3D) :=
    fun q => if hq : q ∈ s then (hex q hq).choose else fun _ => ContinuousLinearMap.id ℝ Phase3D
  have hJ_spec : ∀ q ∈ s, ∀ t ∈ Icc (0 : ℝ) T,
      HasFDerivAt (fun p => Φ p t) (J q t) q ∧ LinearMap.det (J q t).toLinearMap = 1 := by
    intro q hq t ht
    simp only [J, dite_eq_left hq]
    exact (hex q hq).choose_spec t ht
  refine ⟨J, hJ_spec, fun t ht => ?_⟩
  exact liouville_volume_image_eq_6D hs
    (fun q hq => (hJ_spec q hq t ht).1.hasFDerivWithinAt)
    (hΦ_inj t ht)
    (fun q hq => by rw [(hJ_spec q hq t ht).2, abs_one])

/-! ## Section 3: Exact Cotangent Morawetz Escape Identity, Non-Trapping & Strict Convexity -/

/-- The **non-radial Herglotz convexity factor** `H_conv(x) = 2 + ⟨x, ∇λ(x)⟩ / λ(x)`.
For radial metrics `λ(x) = n(‖x‖)²`, this reduces identically to `2 (r n(r))' / n(r)`, the
classical Herglotz no-waveguide condition! -/
noncomputable def nonradialHerglotzFactor {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (lam : V → ℝ) (gradLam : V → V) (x : V) : ℝ :=
  2 + inner ℝ x (gradLam x) / lam x

/-- **CROWN JEWEL 2A — Exact Cotangent Morawetz / Virial Escape Identity:**
Along EVERY Hamiltonian trajectory `(γ, p)` of `conformalHamiltonianVF lam gradLam` on `[a, b]`,
`d/dt ⟨γ(t), p(t)⟩ = H₁(γ(t), p(t)) · (2 + ⟨γ(t), ∇λ(γ(t))⟩ / λ(γ(t)))` identically! -/
theorem conformal_hamiltonian_morawetz_deriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {lam : V → ℝ} {gradLam : V → V} {γ p : ℝ → V} {a b : ℝ}
    (hlam_pos : ∀ t ∈ Icc a b, 0 < lam (γ t))
    (hham : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF lam gradLam (γ t, p t)) (Icc a b) t) :
    ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => inner ℝ (γ s) (p s))
        (conformalHamiltonian lam (γ t, p t) * nonradialHerglotzFactor lam gradLam (γ t))
        (Icc a b) t := by
  intro t ht
  have hγ_d : HasDerivWithinAt γ ((1 / lam (γ t)) • p t) (Icc a b) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt t (hham t ht)
  have hp_d : HasDerivWithinAt p
      ((‖p t‖ ^ 2 / (2 * lam (γ t) ^ 2)) • gradLam (γ t)) (Icc a b) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt t (hham t ht)
  have hd := hγ_d.inner ℝ hp_d
  convert hd using 1
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conformalHamiltonian,
    nonradialHerglotzFactor]
  simp only [starRingEnd_apply, star_trivial]
  field_simp [(hlam_pos t ht).ne']
  ring

/-- **CROWN JEWEL 2B — Arbitrary-Amplitude Global Non-Trapping Time Bound:**
Under the pointwise non-radial Herglotz convexity lower bound `nonradialHerglotzFactor ≥ c_H > 0`
and upper bound `λ ≤ Λ_max` on `closedBall 0 R`, EVERY conformal Hamiltonian trajectory with
energy `E₀ = H₁(γ 0, p 0) > 0` staying in `closedBall 0 R` on `[0, T]` satisfies:
`T ≤ (2 * R / c_H) * √(2 * Λ_max / E₀)` (and on the unit coball `2 E₀ = 1`,
`T ≤ 4 * R * √Λ_max / c_H`), with ZERO small-perturbation assumption! -/
theorem nonradial_conformal_nontrapping_time_bound_3D {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {lam : V → ℝ} {gradLam : V → V} {γ p : ℝ → V}
    {R T c_H Λ_max : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hcH : 0 < c_H) (hΛ : 0 < Λ_max)
    (hstay : ∀ t ∈ Icc (0 : ℝ) T, ‖γ t‖ ≤ R)
    (hlam_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < lam (γ t))
    (hlam_hi : ∀ t ∈ Icc (0 : ℝ) T, lam (γ t) ≤ Λ_max)
    (hherg : ∀ t ∈ Icc (0 : ℝ) T, c_H ≤ nonradialHerglotzFactor lam gradLam (γ t))
    (hham : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF lam gradLam (γ t, p t)) (Icc 0 T) t)
    (hlam_d : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => lam (γ s))
        (inner ℝ (gradLam (γ t)) ((1 / lam (γ t)) • p t)) (Icc 0 T) t)
    (hE₀ : 0 < conformalHamiltonian lam (γ 0, p 0)) :
    let E₀ : ℝ := conformalHamiltonian lam (γ 0, p 0)
    T * (E₀ * c_H) ≤ 2 * R * √(2 * E₀ * Λ_max) ∧
    T ≤ (2 * R / c_H) * √(2 * Λ_max / E₀) := by
  intro E₀
  have hH := conformal_hamiltonian_const_Icc hT hlam_pos hham hlam_d
  have hW_d := conformal_hamiltonian_morawetz_deriv hlam_pos hham
  have hW_inc : T * (E₀ * c_H) ≤ inner ℝ (γ T) (p T) - inner ℝ (γ 0) (p 0) := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => inner ℝ (γ s) (p s))
        (fun s => conformalHamiltonian lam (γ s, p s) * nonradialHerglotzFactor lam gradLam (γ s))
        hT_pos
        (fun s hs => (hW_d s hs).continuousWithinAt)
        (fun s hs => (hW_d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      have hc_icc : c ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hc
      have hge : E₀ * c_H ≤
          conformalHamiltonian lam (γ c, p c) * nonradialHerglotzFactor lam gradLam (γ c) := by
        rw [hH c hc_icc]
        exact mul_le_mul_of_nonneg_left (hherg c hc_icc) hE₀.le
      rw [hslope, sub_zero, le_div_iff₀ hT_pos] at hge
      linarith
  have hp_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖p t‖ ≤ √(2 * E₀ * Λ_max) := by
    intro t ht
    have hEq : ‖p t‖ ^ 2 = 2 * E₀ * lam (γ t) := by
      have htH := hH t ht
      dsimp only [E₀, conformalHamiltonian] at htH ⊢
      have hlt := (hlam_pos t ht).ne'
      field_simp [hlt] at htH ⊢
      linarith
    have hsq : ‖p t‖ ^ 2 ≤ 2 * E₀ * Λ_max := by
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (hlam_hi t ht) (by positivity)
    calc ‖p t‖ = √(‖p t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(2 * E₀ * Λ_max) := Real.sqrt_le_sqrt hsq
  have hW_bd : ∀ t ∈ Icc (0 : ℝ) T, |inner ℝ (γ t) (p t)| ≤ R * √(2 * E₀ * Λ_max) := by
    intro t ht
    calc |inner ℝ (γ t) (p t)|
        ≤ ‖γ t‖ * ‖p t‖ := abs_real_inner_le_norm _ _
      _ ≤ R * √(2 * E₀ * Λ_max) :=
          mul_le_mul (hstay t ht) (hp_bd t ht) (norm_nonneg _) hR
  have hdiff_le : inner ℝ (γ T) (p T) - inner ℝ (γ 0) (p 0) ≤ 2 * R * √(2 * E₀ * Λ_max) := by
    have h1 := (abs_le.1 (hW_bd T ⟨hT, le_rfl⟩)).2
    have h2 := (abs_le.1 (hW_bd 0 ⟨le_rfl, hT⟩)).1
    linarith
  have hmain : T * (E₀ * c_H) ≤ 2 * R * √(2 * E₀ * Λ_max) := hW_inc.trans hdiff_le
  refine ⟨hmain, ?_⟩
  have hsqrt_eq : √(2 * E₀ * Λ_max) / E₀ = √(2 * Λ_max / E₀) := by
    have hE₀_ne : E₀ ≠ 0 := hE₀.ne'
    have hpos_r : 0 ≤ √(2 * Λ_max / E₀) := Real.sqrt_nonneg _
    have hpos_l : 0 ≤ √(2 * E₀ * Λ_max) / E₀ := div_nonneg (Real.sqrt_nonneg _) hE₀.le
    refine (sq_eq_sq₀ hpos_l hpos_r).1 ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hE₀_ne]
  have hT_le : T ≤ (2 * R * √(2 * E₀ * Λ_max)) / (E₀ * c_H) :=
    (le_div_iff₀ (mul_pos hE₀ hcH)).2 hmain
  calc T ≤ (2 * R * √(2 * E₀ * Λ_max)) / (E₀ * c_H) := hT_le
    _ = (2 * R / c_H) * (√(2 * E₀ * Λ_max) / E₀) := by ring
    _ = (2 * R / c_H) * √(2 * Λ_max / E₀) := by rw [hsqrt_eq]

/-- **CROWN JEWEL 2C — Strict Geodesic Convexity, Strict Exit Transversality & Exit-Time
Uniqueness:**
Under `nonradialHerglotzFactor > 0` on a trajectory `(γ, p)` on `[0, τ]` (`τ > 0`) with `E₀ > 0`:
1. `t ↦ ⟨γ t, p t⟩` is strictly increasing on `[0, τ]`.
2. **Strict convexity (zero interior tangencies):** if `‖γ 0‖ ≤ R` and `‖γ τ‖ ≤ R`, then
   `‖γ t‖ < R` for EVERY interior time `t ∈ Ioo 0 τ`.
3. **Strict exit transversality:** if `‖γ 0‖ ≤ R` and `‖γ τ‖ = R`, then `0 < ⟨γ τ, p τ⟩` AND
   `0 < ⟨γ τ, (1 / lam (γ τ)) • p τ⟩`. -/
theorem nonradial_conformal_strict_convexity_and_transversal_exit_3D {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {lam : V → ℝ} {gradLam : V → V}
    {γ p : ℝ → V} {R τ : ℝ}
    (hR : 0 ≤ R) (hτ : 0 < τ)
    (hlam_pos : ∀ t ∈ Icc (0 : ℝ) τ, 0 < lam (γ t))
    (hherg : ∀ t ∈ Icc (0 : ℝ) τ, 0 < nonradialHerglotzFactor lam gradLam (γ t))
    (hham : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF lam gradLam (γ t, p t)) (Icc 0 τ) t)
    (hlam_d : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s => lam (γ s))
        (inner ℝ (gradLam (γ t)) ((1 / lam (γ t)) • p t)) (Icc 0 τ) t)
    (hE₀ : 0 < conformalHamiltonian lam (γ 0, p 0)) :
    StrictMonoOn (fun s => inner ℝ (γ s) (p s)) (Icc 0 τ) ∧
    (‖γ 0‖ ≤ R → ‖γ τ‖ ≤ R → ∀ t ∈ Ioo (0 : ℝ) τ, ‖γ t‖ < R) ∧
    (‖γ 0‖ ≤ R → ‖γ τ‖ = R →
      0 < inner ℝ (γ τ) (p τ) ∧ 0 < inner ℝ (γ τ) ((1 / lam (γ τ)) • p τ)) := by
  have hH := conformal_hamiltonian_const_Icc hτ.le hlam_pos hham hlam_d
  have hW_d := conformal_hamiltonian_morawetz_deriv hlam_pos hham
  have hW_mono : StrictMonoOn (fun s => inner ℝ (γ s) (p s)) (Icc 0 τ) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hsub : Icc s₁ s₂ ⊆ Icc (0 : ℝ) τ := fun u hu => ⟨hs₁.1.trans hu.1, hu.2.trans hs₂.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => inner ℝ (γ s) (p s))
      (fun s => conformalHamiltonian lam (γ s, p s) * nonradialHerglotzFactor lam gradLam (γ s))
      hlt
      (fun s hs => ((hW_d s (hsub hs)).mono hsub).continuousWithinAt)
      (fun s hs => ((hW_d s (hsub (Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2))
    have hc_icc : c ∈ Icc (0 : ℝ) τ := hsub (Ioo_subset_Icc_self hc)
    have hpos : 0 < (inner ℝ (γ s₂) (p s₂) - inner ℝ (γ s₁) (p s₁)) / (s₂ - s₁) := by
      rw [← hslope, hH c hc_icc]
      exact mul_pos hE₀ (hherg c hc_icc)
    have hdiff := (div_pos_iff_of_pos_right (sub_pos.2 hlt)).1 hpos
    linarith
  have hρ_d : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s => ‖γ s‖ ^ 2) ((2 / lam (γ t)) * inner ℝ (γ t) (p t))
        (Icc 0 τ) t := by
    intro t ht
    have hγ_d : HasDerivWithinAt γ ((1 / lam (γ t)) • p t) (Icc 0 τ) t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt t (hham t ht)
    have h := hγ_d.inner ℝ hγ_d
    have heq : (fun s => inner ℝ (γ s) (γ s)) = (fun s => ‖γ s‖ ^ 2) :=
      funext fun s => real_inner_self_eq_norm_sq _
    rw [heq] at h
    convert h using 1
    rw [inner_smul_left, inner_smul_right, real_inner_comm (p t) (γ t)]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hρ_lt_of_W_neg : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc (0 : ℝ) τ → s₂ ∈ Icc (0 : ℝ) τ → s₁ < s₂ →
      (∀ u ∈ Ioo s₁ s₂, inner ℝ (γ u) (p u) < 0) → ‖γ s₂‖ ^ 2 < ‖γ s₁‖ ^ 2 := by
    intro s₁ s₂ hs₁ hs₂ hlt hneg
    have hsub : Icc s₁ s₂ ⊆ Icc (0 : ℝ) τ := fun u hu => ⟨hs₁.1.trans hu.1, hu.2.trans hs₂.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => ‖γ s‖ ^ 2)
      (fun s => (2 / lam (γ s)) * inner ℝ (γ s) (p s))
      hlt
      (fun s hs => ((hρ_d s (hsub hs)).mono hsub).continuousWithinAt)
      (fun s hs => ((hρ_d s (hsub (Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2))
    have hc_icc : c ∈ Icc (0 : ℝ) τ := hsub (Ioo_subset_Icc_self hc)
    have hneg_val : (‖γ s₂‖ ^ 2 - ‖γ s₁‖ ^ 2) / (s₂ - s₁) < 0 := by
      rw [← hslope]
      exact mul_neg_of_pos_of_neg (div_pos two_pos (hlam_pos c hc_icc)) (hneg c hc)
    have hdiff := (div_neg_iff.1 hneg_val).resolve_left fun h => by linarith [h.2]
    linarith [hdiff.1]
  have hρ_lt_of_W_pos : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc (0 : ℝ) τ → s₂ ∈ Icc (0 : ℝ) τ → s₁ < s₂ →
      (∀ u ∈ Ioo s₁ s₂, 0 < inner ℝ (γ u) (p u)) → ‖γ s₁‖ ^ 2 < ‖γ s₂‖ ^ 2 := by
    intro s₁ s₂ hs₁ hs₂ hlt hpos
    have hsub : Icc s₁ s₂ ⊆ Icc (0 : ℝ) τ := fun u hu => ⟨hs₁.1.trans hu.1, hu.2.trans hs₂.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => ‖γ s‖ ^ 2)
      (fun s => (2 / lam (γ s)) * inner ℝ (γ s) (p s))
      hlt
      (fun s hs => ((hρ_d s (hsub hs)).mono hsub).continuousWithinAt)
      (fun s hs => ((hρ_d s (hsub (Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2))
    have hc_icc : c ∈ Icc (0 : ℝ) τ := hsub (Ioo_subset_Icc_self hc)
    have hpos_val : 0 < (‖γ s₂‖ ^ 2 - ‖γ s₁‖ ^ 2) / (s₂ - s₁) := by
      rw [← hslope]
      exact mul_pos (div_pos two_pos (hlam_pos c hc_icc)) (hpos c hc)
    have hdiff := (div_pos_iff_of_pos_right (sub_pos.2 hlt)).1 hpos_val
    linarith
  have hstrict_int : ‖γ 0‖ ≤ R → ‖γ τ‖ ≤ R → ∀ t ∈ Ioo (0 : ℝ) τ, ‖γ t‖ < R := by
    intro h0 hτ_le t ht
    have ht_icc : t ∈ Icc (0 : ℝ) τ := Ioo_subset_Icc_self ht
    have hsq_lt : ‖γ t‖ ^ 2 < R ^ 2 := by
      rcases lt_or_ge (inner ℝ (γ t) (p t)) 0 with hneg | hnn
      · have hlt := hρ_lt_of_W_neg ⟨le_rfl, hτ.le⟩ ht_icc ht.1 fun u hu =>
          (hW_mono ⟨hu.1.le, hu.2.le.trans ht.2.le⟩ ht_icc hu.2).trans hneg
        have h0_sq : ‖γ 0‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (γ 0)]) h0
        exact hlt.trans_le h0_sq
      · have hlt := hρ_lt_of_W_pos ht_icc ⟨hτ.le, le_rfl⟩ ht.2 fun u hu =>
          hnn.trans_lt (hW_mono ht_icc ⟨ht.1.le.trans hu.1.le, hu.2.le⟩ hu.1)
        have hτ_sq : ‖γ τ‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (γ τ)]) hτ_le
        exact hlt.trans_le hτ_sq
    by_contra hge
    push Not at hge
    have hsq_ge : R ^ 2 ≤ ‖γ t‖ ^ 2 := sq_le_sq' (by linarith) hge
    linarith
  have htrans : ‖γ 0‖ ≤ R → ‖γ τ‖ = R →
      0 < inner ℝ (γ τ) (p τ) ∧ 0 < inner ℝ (γ τ) ((1 / lam (γ τ)) • p τ) := by
    intro h0 hτ_eq
    have hW_pos : 0 < inner ℝ (γ τ) (p τ) := by
      by_contra hle
      push Not at hle
      have hlt := hρ_lt_of_W_neg ⟨le_rfl, hτ.le⟩ ⟨hτ.le, le_rfl⟩ hτ fun u hu =>
        (hW_mono (Ioo_subset_Icc_self hu) ⟨hτ.le, le_rfl⟩ hu.2).trans_le hle
      have h0_sq : ‖γ 0‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (γ 0)]) h0
      rw [hτ_eq] at hlt
      linarith
    refine ⟨hW_pos, ?_⟩
    rw [inner_smul_right]
    exact mul_pos (div_pos one_pos (hlam_pos τ ⟨hτ.le, le_rfl⟩)) hW_pos
  exact ⟨hW_mono, hstrict_int, htrans⟩

/-- **Uniqueness of the Positive Boundary Exit Time:**
Under non-radial Herglotz convexity, a trajectory staying in `closedBall 0 R` on
`[0, max τ₁ τ₂]` with `‖γ 0‖ ≤ R` can hit `sphere 0 R` at most ONCE at positive times. -/
theorem nonradial_conformal_exitTime_unique_3D {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {lam : V → ℝ} {gradLam : V → V} {γ p : ℝ → V} {R τ₁ τ₂ : ℝ}
    (hR : 0 ≤ R) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hlam_pos : ∀ t ∈ Icc (0 : ℝ) (max τ₁ τ₂), 0 < lam (γ t))
    (hherg : ∀ t ∈ Icc (0 : ℝ) (max τ₁ τ₂), 0 < nonradialHerglotzFactor lam gradLam (γ t))
    (hham : ∀ t ∈ Icc (0 : ℝ) (max τ₁ τ₂),
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF lam gradLam (γ t, p t)) (Icc 0 (max τ₁ τ₂)) t)
    (hlam_d : ∀ t ∈ Icc (0 : ℝ) (max τ₁ τ₂),
      HasDerivWithinAt (fun s => lam (γ s))
        (inner ℝ (gradLam (γ t)) ((1 / lam (γ t)) • p t)) (Icc 0 (max τ₁ τ₂)) t)
    (hE₀ : 0 < conformalHamiltonian lam (γ 0, p 0))
    (h0 : ‖γ 0‖ ≤ R) (h1 : ‖γ τ₁‖ = R) (h2 : ‖γ τ₂‖ = R) :
    τ₁ = τ₂ := by
  have hconv := (nonradial_conformal_strict_convexity_and_transversal_exit_3D hR
    (lt_of_lt_of_le hτ₁ (le_max_left _ _)) hlam_pos hherg hham hlam_d hE₀).2.1
  have hmax_le : ‖γ (max τ₁ τ₂)‖ ≤ R := by
    rcases le_total τ₁ τ₂ with hle | hle
    · rw [max_eq_right hle, h2]
    · rw [max_eq_left hle, h1]
  rcases lt_trichotomy τ₁ τ₂ with hlt | heq | hgt
  · have hlt_R := hconv h0 hmax_le τ₁ ⟨hτ₁, lt_of_lt_of_le hlt (le_max_right _ _)⟩
    linarith
  · exact heq
  · have hlt_R := hconv h0 hmax_le τ₂ ⟨hτ₂, lt_of_lt_of_le hgt (le_max_left _ _)⟩
    linarith

/-! ## Section 4: Continuity & `C¹` Regularity of the Non-Radial Boundary Exit Time -/

/-- **Local Existence & Continuity of the Transversal Boundary Crossing Time:**
Given a continuous flow `Φ : E → ℝ → V` near `(q₀, τ₀)` with `‖Φ q₀ τ₀‖ = R` and strictly positive
radial derivative `d/dt (‖Φ q₀ t‖²)|_{t=τ₀} > 0` (supplied by Crown Jewel 2C), for every `ε > 0`
there exists a neighborhood of `q₀` where `t ↦ ‖Φ q t‖` crosses `R` inside `(τ₀ - ε, τ₀ + ε)`. -/
theorem exists_transversal_crossing_near {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Φ : E → ℝ → V} {q₀ : E} {τ₀ R r : ℝ} {v₀ : V}
    (hR : 0 ≤ R) (hr : 0 < r) (hbdry : ‖Φ q₀ τ₀‖ = R)
    (hΦ_cont : ContinuousOn (fun z : E × ℝ => Φ z.1 z.2)
      (Metric.ball q₀ r ×ˢ Icc (τ₀ - r) (τ₀ + r)))
    (hΦ_t : HasDerivAt (Φ q₀) v₀ τ₀)
    (htrans : 0 < inner ℝ (Φ q₀ τ₀) v₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.ball q₀ δ,
      ∃ t ∈ Ioo (τ₀ - ε) (τ₀ + ε), ‖Φ q t‖ = R := by
  intro ε hε
  have hρ_d : HasDerivAt (fun s => ‖Φ q₀ s‖ ^ 2) (2 * inner ℝ (Φ q₀ τ₀) v₀) τ₀ := by
    have h := hΦ_t.inner ℝ hΦ_t
    have heq : (fun s => inner ℝ (Φ q₀ s) (Φ q₀ s)) = (fun s => ‖Φ q₀ s‖ ^ 2) :=
      funext fun s => real_inner_self_eq_norm_sq _
    rw [heq] at h
    convert h using 1
    rw [real_inner_comm (Φ q₀ τ₀) v₀]; ring
  have hslope_pos : 0 < 2 * inner ℝ (Φ q₀ τ₀) v₀ := by linarith
  have hl := (hasDerivAt_iff_tendsto_slope.1 hρ_d).eventually (Ioi_mem_nhds hslope_pos)
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.1 hl
  let step : ℝ := min (min (ε / 2) (η / 2)) (r / 2)
  have hstep_pos : 0 < step := lt_min (lt_min (half_pos hε) (half_pos hη_pos)) (half_pos hr)
  have hstep_lt_η : step < η :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη_pos)
  have hstep_lt_r : step < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hstep_lt_ε : step < ε :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hneg_l : ‖Φ q₀ (τ₀ - step)‖ ^ 2 < R ^ 2 := by
    have hmem : τ₀ - step ∈ Metric.ball τ₀ η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hstep_pos]
      exact hstep_lt_η
    have hs : 0 < slope (fun s => ‖Φ q₀ s‖ ^ 2) τ₀ (τ₀ - step) :=
      hη ⟨hmem, by change τ₀ - step ≠ τ₀; linarith⟩
    rw [slope_def_field, hbdry] at hs
    have hnum_neg := (div_pos_iff.1 hs).resolve_left fun h => by linarith [h.2]
    linarith [hnum_neg.1]
  have hpos_r : R ^ 2 < ‖Φ q₀ (τ₀ + step)‖ ^ 2 := by
    have hmem : τ₀ + step ∈ Metric.ball τ₀ η := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hstep_pos]
      exact hstep_lt_η
    have hs : 0 < slope (fun s => ‖Φ q₀ s‖ ^ 2) τ₀ (τ₀ + step) :=
      hη ⟨hmem, by change τ₀ + step ≠ τ₀; linarith⟩
    rw [slope_def_field, hbdry] at hs
    have hnum_pos := (div_pos_iff_of_pos_right (by linarith : 0 < (τ₀ + step) - τ₀)).1 hs
    linarith
  have hcont_l : ContinuousAt (fun q => ‖Φ q (τ₀ - step)‖ ^ 2) q₀ := by
    have h1 : ContinuousOn (fun q => ‖Φ q (τ₀ - step)‖ ^ 2) (Metric.ball q₀ r) := by
      have hmap : ContinuousOn (fun q => (q, τ₀ - step)) (Metric.ball q₀ r) :=
        continuousOn_id.prodMk continuousOn_const
      have hsub : MapsTo (fun q => (q, τ₀ - step)) (Metric.ball q₀ r)
          (Metric.ball q₀ r ×ˢ Icc (τ₀ - r) (τ₀ + r)) := fun q hq =>
        ⟨hq, ⟨by linarith, by linarith⟩⟩
      exact (continuous_norm.pow 2).comp_continuousOn (hΦ_cont.comp hmap hsub)
    exact h1.continuousAt (Metric.ball_mem_nhds q₀ hr)
  have hcont_r : ContinuousAt (fun q => ‖Φ q (τ₀ + step)‖ ^ 2) q₀ := by
    have h1 : ContinuousOn (fun q => ‖Φ q (τ₀ + step)‖ ^ 2) (Metric.ball q₀ r) := by
      have hmap : ContinuousOn (fun q => (q, τ₀ + step)) (Metric.ball q₀ r) :=
        continuousOn_id.prodMk continuousOn_const
      have hsub : MapsTo (fun q => (q, τ₀ + step)) (Metric.ball q₀ r)
          (Metric.ball q₀ r ×ˢ Icc (τ₀ - r) (τ₀ + r)) := fun q hq =>
        ⟨hq, ⟨by linarith, by linarith⟩⟩
      exact (continuous_norm.pow 2).comp_continuousOn (hΦ_cont.comp hmap hsub)
    exact h1.continuousAt (Metric.ball_mem_nhds q₀ hr)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1
    (hcont_l.eventually (Iio_mem_nhds hneg_l))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.1
    (hcont_r.eventually (Ioi_mem_nhds hpos_r))
  let δ : ℝ := min r (min δ₁ δ₂)
  refine ⟨δ, lt_min hr (lt_min hδ₁_pos hδ₂_pos), fun q hq => ?_⟩
  have hq_r : q ∈ Metric.ball q₀ r := Metric.ball_subset_ball (min_le_left _ _) hq
  have hq_l : ‖Φ q (τ₀ - step)‖ ^ 2 < R ^ 2 :=
    hδ₁ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hq)
  have hq_u : R ^ 2 < ‖Φ q (τ₀ + step)‖ ^ 2 :=
    hδ₂ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hq)
  have hcont_t : ContinuousOn (fun s => ‖Φ q s‖ ^ 2) (Icc (τ₀ - step) (τ₀ + step)) := by
    have hmap : ContinuousOn (fun s => (q, s)) (Icc (τ₀ - step) (τ₀ + step)) :=
      continuousOn_const.prodMk continuousOn_id
    have hsub : MapsTo (fun s => (q, s)) (Icc (τ₀ - step) (τ₀ + step))
        (Metric.ball q₀ r ×ˢ Icc (τ₀ - r) (τ₀ + r)) := fun s hs =>
      ⟨hq_r, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    exact (continuous_norm.pow 2).comp_continuousOn (hΦ_cont.comp hmap hsub)
  have hmem_ivt : R ^ 2 ∈ Ioo (‖Φ q (τ₀ - step)‖ ^ 2) (‖Φ q (τ₀ + step)‖ ^ 2) := ⟨hq_l, hq_u⟩
  obtain ⟨t, ht_ioo, ht_eq⟩ := intermediate_value_Ioo (by linarith : τ₀ - step ≤ τ₀ + step)
    hcont_t hmem_ivt
  refine ⟨t, ⟨by linarith [ht_ioo.1], by linarith [ht_ioo.2]⟩, ?_⟩
  exact (sq_eq_sq₀ (norm_nonneg _) hR).1 ht_eq

/-- **CROWN JEWEL 3 — Elementary `C¹` Regularity of the Non-Radial Boundary Exit Time:**
For ANY jointly `C¹` flow `Φ : E → ℝ → V` at `(q₀, τ₀)` with `‖Φ q₀ τ₀‖ = R`, strict outward
transversality `0 < ⟨Φ q₀ τ₀, v₀⟩` (supplied unconditionally by Crown Jewel 2C!), and any
exit-time map `τ : E → ℝ` continuous at `q₀` (`τ q₀ = τ₀`) satisfying `‖Φ q (τ q)‖ = R` near `q₀`,
`τ` is **Fréchet differentiable at `q₀`** with exact derivative:
`Dτ(q₀)(dq) = -⟨Φ q₀ τ₀, J₀ dq⟩ / ⟨Φ q₀ τ₀, v₀⟩`. -/
theorem transversal_exitTime_hasFDerivAt {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Φ : E → ℝ → V} {τ : E → ℝ} {J₀ : E →L[ℝ] V} {q₀ : E} {τ₀ R : ℝ} {v₀ : V}
    (hτ₀ : τ q₀ = τ₀)
    (hτ_cont : ContinuousAt τ q₀)
    (hbdry : ∀ᶠ q in 𝓝 q₀, ‖Φ q (τ q)‖ = R)
    (hΦ_d : HasFDerivAt (fun z : E × ℝ => Φ z.1 z.2)
      (J₀.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight v₀) (q₀, τ₀))
    (htrans : 0 < inner ℝ (Φ q₀ τ₀) v₀) :
    let Dτ : E →L[ℝ] ℝ :=
      (-(1 / inner ℝ (Φ q₀ τ₀) v₀)) • ((innerSL ℝ (Φ q₀ τ₀)).comp J₀)
    HasFDerivAt τ Dτ q₀ := by
  intro Dτ
  let x₀ : V := Φ q₀ τ₀
  let α : ℝ := 2 * inner ℝ x₀ v₀
  have hα_pos : 0 < α := by dsimp only [α, x₀]; linarith
  let L_full : (E × ℝ) →L[ℝ] V :=
    J₀.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight v₀
  let g : E × ℝ → ℝ := fun z => ‖Φ z.1 z.2‖ ^ 2 - R ^ 2
  let Dg : (E × ℝ) →L[ℝ] ℝ := ((2 : ℝ) • innerSL ℝ x₀).comp L_full
  have hg_d : HasFDerivAt g Dg (q₀, τ₀) := by
    have h1 := (hasFDerivAt_norm_sq_real x₀).comp (q₀, τ₀) hΦ_d
    exact h1.sub_const (R ^ 2)
  have hDg_eval : ∀ (dq : E) (dt : ℝ), Dg (dq, dt) = α * (dt - Dτ dq) := by
    intro dq dt
    simp only [Dg, Dτ, L_full, α, x₀, ContinuousLinearMap.comp_apply,
      smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_right,
      inner_smul_right, smul_eq_mul]
    field_simp [htrans.ne']
    ring
  have hg_zero : ∀ᶠ q in 𝓝 q₀, g (q, τ q) = 0 :=
    hbdry.mono fun q hq => by simp [g, hq]
  have hg_0 : g (q₀, τ₀) = 0 := by
    have := hbdry.self_of_nhds
    simp [g, ← hτ₀, this]
  -- Pull back the little-o estimate for `g` along `q ↦ (q, τ q)`:
  have hpair_tend : Tendsto (fun q => (q, τ q)) (𝓝 q₀) (𝓝 (q₀, τ₀)) := by
    rw [← hτ₀]
    exact (continuousAt_id.prodMk hτ_cont).tendsto
  have hg_o : ∀ c > 0, ∀ᶠ q in 𝓝 q₀,
      |Dg (q - q₀, τ q - τ₀)| ≤ c * (‖q - q₀‖ + |τ q - τ₀|) := by
    intro c hc
    have hlo := (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hg_d)) hc
    have hpull := hpair_tend.eventually hlo
    filter_upwards [hpull, hg_zero] with q hq hqz
    rw [hqz, hg_0, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs] at hq
    have hpair_norm : ‖(q, τ q) - (q₀, τ₀)‖ ≤ ‖q - q₀‖ + |τ q - τ₀| := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _))
        (by simp [Real.norm_eq_abs, norm_nonneg (q - q₀)])
    exact hq.trans (mul_le_mul_of_nonneg_left hpair_norm hc.le)
  -- Step 1: Lipschitz bound `|τ q - τ₀| ≤ C_lip * ‖q - q₀‖` near `q₀`!
  have hlip : ∀ᶠ q in 𝓝 q₀, |τ q - τ₀| ≤ (2 * ‖Dτ‖ + 1) * ‖q - q₀‖ := by
    filter_upwards [hg_o (α / 2) (half_pos hα_pos)] with q hq
    rw [hDg_eval, abs_mul, abs_of_pos hα_pos] at hq
    have htri : |τ q - τ₀| - |Dτ (q - q₀)| ≤ |τ q - τ₀ - Dτ (q - q₀)| := abs_sub_abs_le_abs_sub _ _
    have hDτ_bd : |Dτ (q - q₀)| ≤ ‖Dτ‖ * ‖q - q₀‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm Dτ (q - q₀)
    have h1 : α * (|τ q - τ₀| - ‖Dτ‖ * ‖q - q₀‖) ≤ (α / 2) * (‖q - q₀‖ + |τ q - τ₀|) := by
      calc α * (|τ q - τ₀| - ‖Dτ‖ * ‖q - q₀‖)
          ≤ α * (|τ q - τ₀| - |Dτ (q - q₀)|) := by
            nlinarith [hα_pos, hDτ_bd]
        _ ≤ α * |τ q - τ₀ - Dτ (q - q₀)| := mul_le_mul_of_nonneg_left htri hα_pos.le
        _ ≤ (α / 2) * (‖q - q₀‖ + |τ q - τ₀|) := hq
    nlinarith [hα_pos]
  -- Step 2: Plug Lipschitz bound back to prove `HasFDerivAt τ Dτ q₀`!
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := 2 * ‖Dτ‖ + 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith [norm_nonneg Dτ]
  have hc_pos : 0 < (ε * α) / M := div_pos (mul_pos hε hα_pos) hM_pos
  filter_upwards [hg_o ((ε * α) / M) hc_pos, hlip] with q hq hqlip
  rw [hDg_eval, abs_mul, abs_of_pos hα_pos] at hq
  rw [Real.norm_eq_abs, hτ₀]
  have hsum_le : ‖q - q₀‖ + |τ q - τ₀| ≤ M * ‖q - q₀‖ := by
    dsimp only [M]; linarith
  have hmul : α * |τ q - τ₀ - Dτ (q - q₀)| ≤ α * (ε * ‖q - q₀‖) := by
    calc α * |τ q - τ₀ - Dτ (q - q₀)|
        ≤ ((ε * α) / M) * (‖q - q₀‖ + |τ q - τ₀|) := hq
      _ ≤ ((ε * α) / M) * (M * ‖q - q₀‖) := mul_le_mul_of_nonneg_left hsum_le hc_pos.le
      _ = α * (ε * ‖q - q₀‖) := by field_simp [hM_pos.ne']
  exact le_of_mul_le_mul_left hmul hα_pos

/-! ## Section 5: Concrete Large-Amplitude Strongly Curved 3D Witness (`quadIndex 1 10`) -/

/-- Closed-form Hessian `D(∇λ₀)(z)` of `λ₀(z) = (quadIndex c₀ c₁ ‖z‖)²` on ALL of `V`. -/
noncomputable def quadIndexHessLam {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c₀ c₁ : ℝ) (z : V) : V →L[ℝ] V :=
  (4 * c₁ * quadIndex c₀ c₁ ‖z‖) • ContinuousLinearMap.id ℝ V +
    ((8 * c₁ ^ 2) • innerSL ℝ z).smulRight z

/-- Explicit closed-form Fréchet derivative of `conformalHamiltonianVF` for `quadIndex c₀ c₁`,
completely discharging `hX_d` in `#1507` `quadIndex_hamiltonian_flow_det_eq_one_3D`! -/
theorem quadIndex_conformalHamiltonianVF_hasFDerivAt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (q : V × V) :
    let lam : V → ℝ := fun z => quadIndex c₀ c₁ ‖z‖ ^ 2
    let gradLam : V → V := fun z => (4 * c₁ * quadIndex c₀ c₁ ‖z‖) • z
    HasFDerivAt (conformalHamiltonianVF lam gradLam)
      (conformalHamiltonianJacobian lam gradLam (quadIndexHessLam c₀ c₁) q) q := by
  intro lam gradLam
  have hq_pos : 0 < quadIndex c₀ c₁ ‖q.1‖ := by
    dsimp only [quadIndex]; nlinarith [sq_nonneg ‖q.1‖]
  have hlam_d : HasFDerivAt lam (innerSL ℝ (gradLam q.1)) q.1 := by
    convert quadIndex_sq_hasFDerivAt (V := V) c₀ c₁ q.1 using 1
    ext d
    simp [gradLam, innerSL_apply_apply]
  have hn_d : HasFDerivAt (fun z : V => quadIndex c₀ c₁ ‖z‖) ((2 * c₁) • innerSL ℝ q.1) q.1 := by
    have h := (hasFDerivAt_const c₀ q.1).add ((hasFDerivAt_norm_sq_real q.1).const_mul c₁)
    have hfun : ((fun _ : V => c₀) + fun z : V => c₁ * ‖z‖ ^ 2) =
        (fun z : V => quadIndex c₀ c₁ ‖z‖) := funext fun _ => rfl
    rw [hfun] at h
    convert h using 1
    ext d
    simp only [smul_apply, zero_add, smul_eq_mul, innerSL_apply_apply]
    ring
  have hgrad_d : HasFDerivAt gradLam (quadIndexHessLam c₀ c₁ q.1) q.1 := by
    have hn4 : HasFDerivAt (fun z : V => 4 * c₁ * quadIndex c₀ c₁ ‖z‖)
        ((4 * c₁) • ((2 * c₁) • innerSL ℝ q.1)) q.1 := hn_d.const_mul (4 * c₁)
    have hid : HasFDerivAt (fun z : V => z) (ContinuousLinearMap.id ℝ V) q.1 := hasFDerivAt_id q.1
    have h := hn4.smul hid
    convert h using 1
    refine ContinuousLinearMap.ext fun d => ?_
    simp only [quadIndexHessLam, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1
    congr 1
    ring
  exact conformalHamiltonianVF_hasFDerivAt (sq_pos_of_pos hq_pos) hlam_d hgrad_d

/-- **CROWN JEWEL 4 — Large-Amplitude Non-Radial Herglotz Convexity & Global Non-Trapping around
Strongly Curved `quadIndex c₀ c₁` (including `quadIndex 1 10` on `B_1 ⊂ ℝ³`):**
For ANY `c₀ > 0`, `c₁ ≥ 0`, `R > 0`, and ANY non-radial `C¹` conformal perturbation
`λ₁(x) = (1 + f(x)) · (quadIndex c₀ c₁ ‖x‖)²` with `1 + f(x) > 0` and
`R * ‖gradf x‖ ≤ (2 - c_H) * (1 + f x)` (so on `B_1` for `quadIndex 1 10`, ANY perturbation with
`‖∇f‖ ≤ (2 - c_H) (1 + f)` — NOT EVEN SMALL!):
`nonradialHerglotzFactor λ₁ (∇λ₁) x ≥ c_H` EVERYWHERE on `closedBall 0 R`, yielding an explicit
global non-trapping time bound and strict exit transversality! -/
theorem quadIndex_nonradial_herglotz_convex_3D {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {c₀ c₁ R c_H : ℝ} {f : V → ℝ} {gradf : V → V}
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁)
    {x : V} (hx : ‖x‖ ≤ R) (hf_pos : 0 < 1 + f x)
    (hgrad_bd : R * ‖gradf x‖ ≤ (2 - c_H) * (1 + f x)) :
    let lam₁ : V → ℝ := fun z => (1 + f z) * quadIndex c₀ c₁ ‖z‖ ^ 2
    let gradLam₁ : V → V := fun z =>
      (quadIndex c₀ c₁ ‖z‖ ^ 2) • gradf z +
        ((1 + f z) * (4 * c₁ * quadIndex c₀ c₁ ‖z‖)) • z
    c_H ≤ nonradialHerglotzFactor lam₁ gradLam₁ x := by
  intro lam₁ gradLam₁
  have hq_pos : 0 < quadIndex c₀ c₁ ‖x‖ := by
    dsimp only [quadIndex]; nlinarith [sq_nonneg ‖x‖]
  have hlam_pos : 0 < lam₁ x := mul_pos hf_pos (sq_pos_of_pos hq_pos)
  have hrad_nn : 0 ≤ 4 * c₁ * ‖x‖ ^ 2 / quadIndex c₀ c₁ ‖x‖ := by positivity
  have hinner_eq : inner ℝ x (gradLam₁ x) / lam₁ x =
      inner ℝ x (gradf x) / (1 + f x) + 4 * c₁ * ‖x‖ ^ 2 / quadIndex c₀ c₁ ‖x‖ := by
    dsimp only [gradLam₁, lam₁]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hf_pos.ne', hq_pos.ne']
  have hcs : -((2 - c_H)) ≤ inner ℝ x (gradf x) / (1 + f x) := by
    have habs : |inner ℝ x (gradf x)| ≤ R * ‖gradf x‖ :=
      (abs_real_inner_le_norm x (gradf x)).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hlow : -((2 - c_H) * (1 + f x)) ≤ inner ℝ x (gradf x) := by
      have := (abs_le.1 (habs.trans hgrad_bd)).1
      linarith
    rw [le_div_iff₀ hf_pos]
    linarith
  rw [nonradialHerglotzFactor, hinner_eq]
  linarith

end MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D
