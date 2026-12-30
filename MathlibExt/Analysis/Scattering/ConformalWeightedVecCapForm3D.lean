/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
public import MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D

/-!
# The `DΦ`-weighted vector cap form and its flat case (BR-12j, J1′ + J2a + J2b + J4)

`ConformalJacobiWeightPerturbation3D` (#1608) bounds the weight error `DΦ₂ − flatD` by `O(√η)` on
chords of a cap of depth `η` below the sphere where the chords end. This file

* (J1′) `varEq_sub_flatD_le_window`, `weight_sub_flat_le_window`: the error accrues only while the
  `g₂`-orbit is where the coefficient differs from the flat one (where `∇f ≠ 0`). With `f = 0`
  outside `S_r`, the bound is `O(√η)` with `η` the depth below `S_r`, on chords of any length, so
  caps at every level are covered;
* (J2a) defines the `DΦ`-weighted vector cap form `wVecCapForm` of a Euclidean lens cap: the
  weighted chord transform `wChord` of #1579 paired with `P_ω w(z)`;
* (J2b) `wVecCapForm_flat`: with the flat weight it is #1592's `vecCapForm`, the sum of the scalar
  cap forms of the components. This is the identity of the integrals that #1592 left unformalized;
* (J4) `wVecCapForm_absorb`, `wVecCapForm_absorb_half`: a scalar flat form bound
  `κ N_h(F) ≤ h⁻³ capForm(F)` (the shape of #1610's `exists_capForm_lower`) and an error bound
  `h⁻³ |Q_{DΦ}(w) − Q_flat(w)| ≤ C (√η + √h) Σᵢ N_h(wᵢ)` give `(κ/2) Σᵢ N_h(wᵢ) ≤ h⁻³ Q_{DΦ}(w)`.

## Scope (read before using)

* The error bound (J2c) is a HYPOTHESIS of J4. It needs `f ∈ C³` with bounds near the cap (the
  `H^{-1/2}` amplitude bound needs `C¹` dependence of `DΦ₂` on the base point) and is not proved.
* The flat form bound (J3) is a hypothesis here, with the norm `N` abstract; #1610 proves it.
* The variational equation of `DΦ₂` (`IsVarEqOn`) and the window are hypotheses, as in #1608.
* The time weight is `exitTime − t`, the time to the exit through `S_R` along the straight line,
  matching `chordTransform` of #1579 on straight chords; only the velocity component of
  `DΦ (0, P_ω w)` is paired.

## References

No mathematical novelty is claimed.

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Real
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D (ConformalChordFlow)
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
open MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## J1′: the weight error only accrues while the orbit is where `∇f ≠ 0` -/

section Compare
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Comparison of linear equations on `[a, b]` with initial difference at most `δ`. -/
theorem linear_ode_compare_on {Y₁ Y₂ : ℝ → F} {B₁ B₂ : ℝ → F →L[ℝ] F} {a b δ M K N : ℝ}
    (hK : 0 ≤ K)
    (h1c : ContinuousOn Y₁ (Icc a b)) (h2c : ContinuousOn Y₂ (Icc a b))
    (h1 : ∀ t ∈ Ico a b, HasDerivWithinAt Y₁ (B₁ t (Y₁ t)) (Ici t) t)
    (h2 : ∀ t ∈ Ico a b, HasDerivWithinAt Y₂ (B₂ t (Y₂ t)) (Ici t) t)
    (h0 : ‖Y₂ a - Y₁ a‖ ≤ δ) (hB₁ : ∀ t ∈ Ico a b, ‖B₁ t‖ ≤ M)
    (hB : ∀ t ∈ Ico a b, ‖B₂ t - B₁ t‖ ≤ K) (hY₁ : ∀ t ∈ Ico a b, ‖Y₁ t‖ ≤ N) :
    ∀ t ∈ Icc a b, ‖Y₂ t - Y₁ t‖ ≤ gronwallBound δ (M + K) (K * N) (t - a) := by
  refine norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => Y₂ t - Y₁ t)
    (f' := fun t => B₂ t (Y₂ t) - B₁ t (Y₁ t))
    (h2c.sub h1c) (fun t ht => (h2 t ht).sub (h1 t ht)) h0 (fun t ht => ?_)
  have hB₂ : ‖B₂ t‖ ≤ M + K := by
    calc ‖B₂ t‖ = ‖B₁ t + (B₂ t - B₁ t)‖ := by rw [add_sub_cancel]
      _ ≤ ‖B₁ t‖ + ‖B₂ t - B₁ t‖ := norm_add_le _ _
      _ ≤ M + K := add_le_add (hB₁ t ht) (hB t ht)
  have heq : B₂ t (Y₂ t) - B₁ t (Y₁ t) = B₂ t (Y₂ t - Y₁ t) + (B₂ t - B₁ t) (Y₁ t) := by
    rw [map_sub, _root_.sub_apply]; abel
  rw [heq]
  calc ‖B₂ t (Y₂ t - Y₁ t) + (B₂ t - B₁ t) (Y₁ t)‖
      ≤ ‖B₂ t‖ * ‖Y₂ t - Y₁ t‖ + ‖B₂ t - B₁ t‖ * ‖Y₁ t‖ :=
        (norm_add_le _ _).trans (add_le_add ((B₂ t).le_opNorm _) ((B₂ t - B₁ t).le_opNorm _))
    _ ≤ (M + K) * ‖Y₂ t - Y₁ t‖ + K * N :=
        add_le_add (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _))
          (mul_le_mul (hB t ht) (hY₁ t ht) (norm_nonneg _) hK)

end Compare

/-- **Weight comparison with a window.** If the coefficient differs from the flat generator only
on a window `[τ₀, τ₀ + L] ⊆ [0, T]` (the time the orbit spends where `∇f ≠ 0`), by at most `K`
there, then `‖D τ − flatD τ‖ ≤ K (1+T) L e^{(1+K)L} e^{T}` on all of `[0, T]`. -/
theorem varEq_sub_flatD_le_window {D G : ℝ → E6 →L[ℝ] E6} {T K τ₀ L : ℝ} (hK : 0 ≤ K)
    (hτ₀ : 0 ≤ τ₀) (hL : 0 ≤ L) (hτT : τ₀ + L ≤ T)
    (hD : IsVarEqOn D G T) (h0 : D 0 = ContinuousLinearMap.id ℝ E6)
    (hG : ∀ τ ∈ Ico 0 T, ‖G τ - flatGen‖ ≤ K)
    (hout : ∀ τ ∈ Ico 0 T, τ ∉ Ico τ₀ (τ₀ + L) → G τ = flatGen) :
    ∀ τ ∈ Icc 0 T, ‖D τ - flatD τ‖ ≤ K * (1 + T) * L * exp ((1 + K) * L) * exp T := by
  set C := ContinuousLinearMap.compL ℝ E6 E6 E6
  have hT : 0 ≤ T := by linarith
  have hfc : ContinuousOn flatD (Icc 0 T) :=
    fun τ _ => (hasDerivAt_flatD τ).continuousAt.continuousWithinAt
  -- common data on a subinterval [a, b] ⊆ [0, T]
  have piece : ∀ a b δ K', 0 ≤ a → b ≤ T → 0 ≤ K' → (∀ τ ∈ Ico a b, ‖G τ - flatGen‖ ≤ K') →
      ‖D a - flatD a‖ ≤ δ → ∀ τ ∈ Icc a b,
        ‖D τ - flatD τ‖ ≤ gronwallBound δ (1 + K') (K' * (1 + T)) (τ - a) := by
    intro a b δ K' ha hb hK' hGK hδ
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
    have hsub' : Ico a b ⊆ Ico 0 T := Ico_subset_Ico ha hb
    refine linear_ode_compare_on (B₁ := fun _ => C flatGen) (B₂ := fun τ => C (G τ)) (M := 1)
      hK' (hfc.mono hsub) (hD.cont.mono hsub)
      (fun τ _ => (hasDerivAt_flatD τ).hasDerivWithinAt) (fun τ hτ => hD.deriv τ (hsub' hτ)) hδ
      (fun _ _ => (norm_compL_apply_le _).trans norm_flatGen_le) (fun τ hτ => ?_)
      (fun τ hτ => (norm_flatD_le (ha.trans hτ.1)).trans (by linarith [hτ.2, (hsub' hτ).2]))
    show ‖C (G τ) - C flatGen‖ ≤ K'
    rw [compL_sub]
    exact (norm_compL_apply_le _).trans (hGK τ hτ)
  have h00 : ‖D 0 - flatD 0‖ ≤ 0 := by rw [h0, flatD_zero, sub_self, norm_zero]
  -- before the window: no error
  have hA : ∀ τ ∈ Icc 0 τ₀, ‖D τ - flatD τ‖ ≤ 0 := fun τ hτ => by
    have := piece 0 τ₀ 0 0 le_rfl (by linarith) le_rfl (fun τ hτ' => by
      rw [hout τ ⟨hτ'.1, by linarith [hτ'.2]⟩ (fun h => absurd h.1 (not_le.2 hτ'.2)), sub_self,
        norm_zero]) h00 τ hτ
    simpa [gronwallBound_ε0] using this
  -- through the window
  set Δ := K * (1 + T) * L * exp ((1 + K) * L) with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hB : ∀ τ ∈ Icc τ₀ (τ₀ + L), ‖D τ - flatD τ‖ ≤ Δ := fun τ hτ => by
    have := piece τ₀ (τ₀ + L) 0 K hτ₀ hτT hK (fun τ hτ' => hG τ ⟨by linarith [hτ'.1],
      by linarith [hτ'.2]⟩) (hA τ₀ ⟨hτ₀, le_rfl⟩) τ hτ
    refine this.trans ((gronwallBound_zero_le (by linarith) (by positivity)).trans ?_)
    have h1 : τ - τ₀ ≤ L := by linarith [hτ.2]
    have h2 : 0 ≤ τ - τ₀ := by linarith [hτ.1]
    rw [hΔ]
    gcongr
  -- after the window: free growth
  have hC : ∀ τ ∈ Icc (τ₀ + L) T, ‖D τ - flatD τ‖ ≤ Δ * exp T := fun τ hτ => by
    have := piece (τ₀ + L) T Δ 0 (by linarith) le_rfl le_rfl (fun τ hτ' => by
      rw [hout τ ⟨by linarith [hτ'.1], hτ'.2⟩ (fun h => absurd h.2 (not_lt.2 hτ'.1)), sub_self,
        norm_zero]) (hB (τ₀ + L) ⟨by linarith, le_rfl⟩) τ hτ
    rw [zero_mul, add_zero, gronwallBound_ε0, one_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hΔ0)
    linarith [hτ.2]
  intro τ hτ
  have hE : 1 ≤ exp T := Real.one_le_exp hT
  rcases le_or_gt τ τ₀ with h1 | h1
  · exact (hA τ ⟨hτ.1, h1⟩).trans (by positivity)
  rcases le_or_gt τ (τ₀ + L) with h2 | h2
  · exact (hB τ ⟨h1.le, h2⟩).trans (le_mul_of_one_le_right hΔ0 hE)
  · exact hC τ ⟨h2.le, hτ.2⟩



/-- The constant of the windowed bound: `K (1+T) · 2√(2r) · e^{(1+K) 2√(2rη₀)} · e^T`. -/
def windowConst (K T r η₀ : ℝ) : ℝ :=
  K * (1 + T) * (2 * √(2 * r)) * exp ((1 + K) * (2 * √(2 * r * η₀))) * exp T

/-- **Windowed weight error (J1′ headline).** Let `τ ↦ DΦ₂ p τ` solve the variational equation on
`[0, T]` (`T` the full chord time, up to `2R`), with a coefficient within `K` of the flat generator,
and equal to it outside a window `[τ₀, τ₀ + L)`: the time the `g₂`-orbit spends where `∇f ≠ 0`.
If `L ≤ 2√(2 r η)` (for `f = 0` outside `S_r` this is the time a near-tangent chord spends at depth
at most `η` below `S_r`, `chord_halfLength_le`) and `η ≤ η₀`, then
`‖DΦ₂ p τ − flatD τ‖ ≤ windowConst K T r η₀ · √η` on all of `[0, T]`. Here `η` is the depth below
`S_r`, not below `S_R`, so this covers caps at every level (review finding F1 on #1608). -/
theorem weight_sub_flat_le_window {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R' : ℝ} (Φ : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R') (p : E6) {G : ℝ → E6 →L[ℝ] E6}
    {r η η₀ K T τ₀ L : ℝ} (hr : 0 ≤ r) (hη₀ : η ≤ η₀) (hK : 0 ≤ K) (hτ₀ : 0 ≤ τ₀) (hL : 0 ≤ L)
    (hτT : τ₀ + L ≤ T) (hLη : L ≤ 2 * √(2 * r * η)) (hD : IsVarEqOn (Φ.DΦ₂ p) G T)
    (hG : ∀ τ ∈ Ico 0 T, ‖G τ - flatGen‖ ≤ K)
    (hout : ∀ τ ∈ Ico 0 T, τ ∉ Ico τ₀ (τ₀ + L) → G τ = flatGen) :
    ∀ τ ∈ Icc 0 T, ‖Φ.DΦ₂ p τ - flatD τ‖ ≤ windowConst K T r η₀ * √η := by
  intro τ hτ
  refine (varEq_sub_flatD_le_window hK hτ₀ hL hτT hD (DPhi_zero Φ p) hG hout τ hτ).trans ?_
  have hT : 0 ≤ T := by linarith
  have hs0 : √(2 * r * η) ≤ √(2 * r * η₀) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hη₀ (by linarith))
  have hsplit : √(2 * r * η) = √(2 * r) * √η := Real.sqrt_mul (by linarith) η
  have hL1 : L ≤ 2 * √(2 * r) * √η := by rw [mul_assoc, ← hsplit]; exact hLη
  have hE : exp ((1 + K) * L) ≤ exp ((1 + K) * (2 * √(2 * r * η₀))) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hLη.trans (by linarith)) (by linarith))
  unfold windowConst
  calc K * (1 + T) * L * exp ((1 + K) * L) * exp T
      ≤ K * (1 + T) * (2 * √(2 * r) * √η) * exp ((1 + K) * (2 * √(2 * r * η₀))) * exp T := by
        gcongr
    _ = _ := by ring

/-! ## J2a: the `DΦ`-weighted vector cap form on a Euclidean cap -/

/-- The time from the point `z + t ω` of the line to its exit through `S_R`. -/
def exitTime (R : ℝ) (z ω : E3) : ℝ := -⟪z, ω⟫_ℝ + √(⟪z, ω⟫_ℝ ^ 2 + R ^ 2 - ‖z‖ ^ 2)

/-- The `DΦ`-weighted chord transform of `P_ω w` along the line `t ↦ z + t ω`: the velocity
component of `DΦ (z + t ω, ω) (exit time − t) (0, P_ω w (z + t ω))`, integrated over `t`. This is
the integrand of #1579's `chordTransform` for a straight chord. -/
def wChord (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (w : E3 → E3) (z ω : E3) : E3 :=
  ∫ t : ℝ, (DΦ (z + t • ω, ω) (exitTime R z ω - t) (0, householderR ω (w (z + t • ω)))).2

/-- **The `DΦ`-weighted vector cap form** of a Euclidean lens cap:
`∫ e^{2D/h} ∫ W_h(z, ω) ⟪P_ω w(z), wChord DΦ w z ω⟫ dω dz`. -/
def wVecCapForm (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (x₀ : E3) (d r η : ℝ)
    (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (w : E3 → E3) : ℝ :=
  ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) *
    ∫ ω : Dir, W h z ω * ⟪householderR ω (w z), wChord DΦ R w z ω⟫_ℝ
      ∂(volume : Measure E3).toSphere

/-! ## J2b: the flat weight gives `vecCapForm` -/

/-- `P_ω` as a continuous linear map. -/
def householderCLM (ω : E3) : E3 →L[ℝ] E3 :=
  (‖ω‖ ^ 2) • ContinuousLinearMap.id ℝ E3 - (2 : ℝ) • (innerSL ℝ ω).smulRight ω

theorem householderCLM_apply (ω a : E3) : householderCLM ω a = householderR ω a := by
  simp [householderCLM, householderR, real_inner_comm, mul_smul]

theorem flatWeight_snd (p : E6) (τ : ℝ) (u : E3) : (flatWeight p τ (0, u)).2 = u := by
  simp [flatWeight, flatD_apply]

/-- A bounded measurable function supported in the ball of radius `ρ` is integrable along every
line. -/
theorem integrable_line {F : E3 → ℝ} {m ρ : ℝ} (hFm : Measurable F) (hm : ∀ z, |F z| ≤ m)
    (hF : ∀ z, ρ < ‖z‖ → F z = 0) (z ω : E3) (hω : ‖ω‖ = 1) :
    Integrable fun t : ℝ => F (z + t • ω) := by
  set A := ‖z‖ + ρ
  refine Integrable.mono' (g := (Icc (-A) A).indicator fun _ => m)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    (hFm.comp (measurable_const.add (measurable_id.smul_const ω))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc (-A) A
  · rw [indicator_of_mem ht, Real.norm_eq_abs]; exact hm _
  · rw [indicator_of_notMem ht, hF _ ?_, norm_zero]
    have h1 : A < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    have h2 := norm_sub_norm_le (t • ω) (-z)
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm] at h2
    linarith

/-- The same for vector-valued functions. -/
theorem integrable_line_vec {F : E3 → E3} {m ρ : ℝ} (hFm : Measurable F) (hm : ∀ z, ‖F z‖ ≤ m)
    (hF : ∀ z, ρ < ‖z‖ → F z = 0) (z ω : E3) (hω : ‖ω‖ = 1) :
    Integrable fun t : ℝ => F (z + t • ω) := by
  set A := ‖z‖ + ρ
  refine Integrable.mono' (g := (Icc (-A) A).indicator fun _ => m)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    (hFm.comp (measurable_const.add (measurable_id.smul_const ω))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc (-A) A
  · rw [indicator_of_mem ht]; exact hm _
  · rw [indicator_of_notMem ht, hF _ ?_, norm_zero]
    have h1 : A < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    have h2 := norm_sub_norm_le (t • ω) (-z)
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm] at h2
    linarith

/-- The line integral of a bounded function supported in a ball is bounded. -/
theorem abs_lineInt_le {F : E3 → ℝ} {m ρ : ℝ} (hm : ∀ z, |F z| ≤ m)
    (hF : ∀ z, ρ < ‖z‖ → F z = 0) (hρ : 0 ≤ ρ) (z ω : E3) (hω : ‖ω‖ = 1) :
    |∫ t : ℝ, F (z + t • ω)| ≤ m * (2 * (‖z‖ + ρ)) := by
  set A := ‖z‖ + ρ
  have hA : 0 ≤ A := by positivity
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hb : ∀ t, ‖F (z + t • ω)‖ ≤ (Icc (-A) A).indicator (fun _ => m) t := fun t => by
    by_cases ht : t ∈ Icc (-A) A
    · rw [indicator_of_mem ht, Real.norm_eq_abs]; exact hm _
    · rw [indicator_of_notMem ht, hF _ ?_, norm_zero]
      have h1 : A < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · linarith [neg_le_abs t]
        · linarith [le_abs_self t]
      have h2 := norm_sub_norm_le (t • ω) (-z)
      rw [norm_smul, hω, mul_one, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm] at h2
      linarith
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    (Filter.Eventually.of_forall hb)).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring

/-- Joint measurability of the line integral in the base point and the direction. -/
theorem stronglyMeasurable_lineInt {F : E3 → ℝ} (hFm : Measurable F) :
    StronglyMeasurable fun p : E3 × E3 => ∫ t : ℝ, F (p.1 + t • p.2) := by
  have h : Measurable fun q : (E3 × E3) × ℝ => F (q.1.1 + q.2 • q.1.2) :=
    hFm.comp ((measurable_fst.comp measurable_fst).add
      (measurable_snd.smul (measurable_snd.comp measurable_fst)))
  exact h.stronglyMeasurable.integral_prod_right'

theorem norm_dir (ω : Dir) : ‖(ω : E3)‖ = 1 := norm_eq_of_mem_sphere ω

/-- The flat weighted chord transform is `P_ω` applied to the line integral of `w`. -/
theorem wChord_flat {w : E3 → E3} {m ρ : ℝ} (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m)
    (hws : ∀ z, ρ < ‖z‖ → w z = 0) (R : ℝ) (z ω : E3) (hω : ‖ω‖ = 1) :
    wChord flatWeight R w z ω = householderR ω (∫ t : ℝ, w (z + t • ω)) := by
  rw [wChord]
  simp only [flatWeight_snd]
  rw [← householderCLM_apply, ← (householderCLM ω).integral_comp_comm
    (integrable_line_vec hwm hwb hws z ω hω)]
  simp only [householderCLM_apply]

/-- Components of the line integral. -/
theorem lineInt_apply {w : E3 → E3} {m ρ : ℝ} (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m)
    (hws : ∀ z, ρ < ‖z‖ → w z = 0) (z ω : E3) (hω : ‖ω‖ = 1) (i : Fin 3) :
    (∫ t : ℝ, w (z + t • ω)) i = ∫ t : ℝ, w (z + t • ω) i := by
  have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (integrable_line_vec hwm hwb hws z ω hω)
  simpa using this.symm

/-- **The flat integrand.** For a unit direction, the inner integrand of the flat weighted form is
the sum over the components of the scalar integrands. -/
theorem flat_integrand {w : E3 → E3} {m ρ : ℝ} (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m)
    (hws : ∀ z, ρ < ‖z‖ → w z = 0) (R : ℝ) (z ω : E3) (hω : ‖ω‖ = 1) :
    ⟪householderR ω (w z), wChord flatWeight R w z ω⟫_ℝ =
      ∑ i, w z i * ∫ t : ℝ, w (z + t • ω) i := by
  rw [wChord_flat hwm hwb hws R z ω hω, inner_householderR_unit hω]
  simp only [lineInt_apply hwm hwb hws z ω hω]

/-- **The flat weight gives the flat vector form (J2b).** On a Euclidean cap, for launch weights
that are measurable, bounded and admissible, and a bounded measurable `w` supported in the cap,
`wVecCapForm flatWeight = vecCapForm` (#1592), i.e. the sum of the scalar cap forms of the
components. This is the identity of the integrals that #1592 left unformalized. -/
theorem wVecCapForm_flat {r₀ R r d η S h B m : ℝ} {x₀ : E3} (hh : 0 < h) (hR : 0 < R) (hrR : r ≤ R)
    (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) {W : ℝ → E3 → Dir → ℝ}
    (hW : ∀ z ∈ lensCap x₀ d r η, ∀ ω, W h z ω ≠ 0 →
      inner ℝ (z + d • x₀) (launch euclidG z ω) ^ 2 ≤ S ^ 2 * h)
    (hWm : Measurable fun p : E3 × Dir => W h p.1 p.2) (hB0 : 0 ≤ B)
    (hWb : ∀ z ω, |W h z ω| ≤ B) {w : E3 → E3} (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m)
    (hws : ∀ z ∉ lensCap x₀ d r η, w z = 0) :
    wVecCapForm flatWeight R x₀ d r η W h w =
      vecCapForm euclidG euclidDg r₀ R x₀ d r η W h w := by
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hws' : ∀ z, r < ‖z‖ → w z = 0 := fun z hz => hws z fun hc => absurd hc.1 (not_le.2 hz)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hwb 0)
  -- components
  have hcm : ∀ i : Fin 3, Measurable fun z => w z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.measurable.comp hwm
  have hcb : ∀ i : Fin 3, ∀ z, |w z i| ≤ m := fun i z => by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (w z) i).trans (hwb z)
  have hcs : ∀ i : Fin 3, ∀ z, r < ‖z‖ → w z i = 0 := fun i z hz => by rw [hws' z hz]; rfl
  have hcs' : ∀ i : Fin 3, ∀ z ∉ lensCap x₀ d r η, w z i = 0 := fun i z hz => by
    rw [hws z hz]; rfl
  -- the ω-integrands
  set L : Fin 3 → E3 → Dir → ℝ := fun i z ω => ∫ t : ℝ, w (z + t • (ω : E3)) i with hL
  have hLm : ∀ i, Measurable fun p : E3 × Dir => L i p.1 p.2 := fun i =>
    ((stronglyMeasurable_lineInt (hcm i)).measurable.comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)))
  have hLb : ∀ i z ω, |L i z ω| ≤ m * (2 * (‖z‖ + r)) := fun i z ω =>
    abs_lineInt_le (hcb i) (hcs i) hr z ω (norm_dir ω)
  have hint_ω : ∀ i z, Integrable (fun ω : Dir => w z i * (W h z ω * L i z ω))
      (volume : Measure E3).toSphere := fun i z => by
    refine Integrable.of_bound (C := m * (B * (m * (2 * (‖z‖ + r)))))
      ((measurable_const.mul ((hWm.comp (measurable_const.prodMk measurable_id)).mul
        ((hLm i).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    · exact hcb i z
    · exact hWb z ω
    · exact hLb i z ω
  -- the pointwise identity
  have hpt : ∀ z, (∫ ω : Dir, W h z ω * ⟪householderR ω (w z), wChord flatWeight R w z ω⟫_ℝ
      ∂(volume : Measure E3).toSphere) =
      ∑ i, w z i * ∫ ω : Dir, W h z ω * L i z ω ∂(volume : Measure E3).toSphere := fun z => by
    have : ∀ ω : Dir, W h z ω * ⟪householderR ω (w z), wChord flatWeight R w z ω⟫_ℝ =
        ∑ i, w z i * (W h z ω * L i z ω) := fun ω => by
      rw [flat_integrand hwm hwb hws' R z ω (norm_dir ω), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [hL]; ring
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => hint_ω i z]
    simp_rw [integral_const_mul]
  -- the z-integrands
  set G : Fin 3 → E3 → ℝ := fun i z => Real.exp (2 * capDepth x₀ d r η z / h) * w z i *
    ∫ ω : Dir, W h z ω * L i z ω ∂(volume : Measure E3).toSphere with hG
  set μS := ((volume : Measure E3).toSphere).real univ
  set CE := Real.exp (((1 + d) * r) ^ 2 / h)
  have hEb : ∀ z, ‖z‖ ≤ r → Real.exp (2 * capDepth x₀ d r η z / h) ≤ CE := fun z hz => by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff_of_pos_right hh, capDepth]
    have h1 : ‖z + d • x₀‖ ≤ (1 + d) * r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hd, hx]; nlinarith
    have h2 : ‖z + d • x₀‖ ^ 2 ≤ ((1 + d) * r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg ((1 + d) * r - η)]
  have hIb : ∀ i z, ‖z‖ ≤ r → |∫ ω : Dir, W h z ω * L i z ω ∂(volume : Measure E3).toSphere| ≤
      B * (m * (2 * (r + r))) * μS := fun i z hz => by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hWb z ω) ((hLb i z ω).trans ?_) (abs_nonneg _) hB0
    gcongr
  have hint_z : ∀ i, Integrable (G i) := fun i => by
    refine Integrable.mono' (g := (Metric.closedBall (0 : E3) r).indicator
      fun _ => CE * m * (B * (m * (2 * (r + r))) * μS))
      ((integrableOn_const (measure_closedBall_lt_top (x := (0 : E3)) (r := r)).ne
        ).integrable_indicator Metric.isClosed_closedBall.measurableSet) ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · refine ((Real.continuous_exp.measurable.comp
        ((measurable_const.mul (by unfold capDepth; fun_prop :
          Measurable fun z => capDepth x₀ d r η z)).div_const
          h)).mul (hcm i)).mul ?_ |>.aestronglyMeasurable
      exact ((hWm.mul (hLm i)).stronglyMeasurable.integral_prod_right').measurable
    by_cases hz : z ∈ Metric.closedBall (0 : E3) r
    · rw [indicator_of_mem hz]
      have hz' : ‖z‖ ≤ r := by simpa using hz
      rw [Real.norm_eq_abs, hG]
      simp only
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      gcongr
      · exact hEb z hz'
      · exact hcb i z
      · exact hIb i z hz'
    · rw [indicator_of_notMem hz, hG]
      have hz' : r < ‖z‖ := by simpa using hz
      simp [hcs i z hz']
  -- assemble
  rw [vecCapForm, wVecCapForm]
  have hrhs : ∀ i : Fin 3, capForm euclidG euclidDg r₀ R x₀ d r η W h (fun z => w z i) =
      ∫ z, G i z := fun i => by
    rw [capForm_euclid_of_le hR hrR hx hd hr₀ hρ hcl hW (hcs' i)]
  simp_rw [hrhs, hpt]
  rw [← integral_finsetSum _ fun i _ => hint_z i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ## J4: absorption, from the flat form bound and the error bound -/

/-- **Absorption (J4).** Assume the scalar flat form bound `κ N_h(F) ≤ h⁻³ capForm(F)` for every
bounded measurable `F` supported in the cap (the shape of #1610's `exists_capForm_lower`, with the
norm `N` abstract), and an error bound `h⁻³ |Q_{DΦ}(w) − Q_flat(w)| ≤ ε Σᵢ N_h(wᵢ)` for the weighted
vector form (J2c, NOT proved here). Then `(κ − ε) Σᵢ N_h(wᵢ) ≤ h⁻³ Q_{DΦ}(w)`. -/
theorem wVecCapForm_absorb {r₀ R r d η S h B m κ ε : ℝ} {x₀ : E3} (hh : 0 < h) (hR : 0 < R)
    (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) {W : ℝ → E3 → Dir → ℝ}
    (hW : ∀ z ∈ lensCap x₀ d r η, ∀ ω, W h z ω ≠ 0 →
      inner ℝ (z + d • x₀) (launch euclidG z ω) ^ 2 ≤ S ^ 2 * h)
    (hWm : Measurable fun p : E3 × Dir => W h p.1 p.2) (hB0 : 0 ≤ B)
    (hWb : ∀ z ω, |W h z ω| ≤ B) {N : (E3 → ℝ) → ℝ}
    (hJ3 : ∀ F : E3 → ℝ, Measurable F → (∃ m, ∀ z, |F z| ≤ m) →
      (∀ z ∉ lensCap x₀ d r η, F z = 0) →
        κ * N F ≤ (h ^ 3)⁻¹ * capForm euclidG euclidDg r₀ R x₀ d r η W h F)
    (DΦ : E6 → ℝ → E6 →L[ℝ] E6) {w : E3 → E3} (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m)
    (hws : ∀ z ∉ lensCap x₀ d r η, w z = 0)
    (hJ2c : |(h ^ 3)⁻¹ * (wVecCapForm DΦ R x₀ d r η W h w -
        wVecCapForm flatWeight R x₀ d r η W h w)| ≤ ε * ∑ i, N fun z => w z i) :
    (κ - ε) * ∑ i, N (fun z => w z i) ≤ (h ^ 3)⁻¹ * wVecCapForm DΦ R x₀ d r η W h w := by
  have hflat := wVecCapForm_flat hh hR hrR hx hd hr₀ hρ hcl hW hWm hB0 hWb hwm hwb hws
  have hsum : κ * ∑ i, N (fun z => w z i) ≤
      (h ^ 3)⁻¹ * wVecCapForm flatWeight R x₀ d r η W h w := by
    rw [hflat, vecCapForm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => hJ3 _
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.measurable.comp hwm)
      ⟨m, fun z => by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (w z) i).trans (hwb z)⟩
      (fun z hz => by rw [hws z hz]; rfl)
  have h2 := (abs_le.1 hJ2c).1
  rw [mul_sub] at h2
  nlinarith

/-- **Absorption for small error (J4, quantitative).** If moreover `N ≥ 0` and the error constant
is `ε = C (√η + √h)` with `C (√η + √h) ≤ κ / 2` (small cap depth, then small `h`; `C`
independent of `h`), the weighted form keeps half the flat constant:
`(κ/2) Σᵢ N_h(wᵢ) ≤ h⁻³ Q_{DΦ}(w)`. -/
theorem wVecCapForm_absorb_half {r₀ R r d η S h B m κ C : ℝ} {x₀ : E3} (hh : 0 < h) (hR : 0 < R)
    (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) {W : ℝ → E3 → Dir → ℝ}
    (hW : ∀ z ∈ lensCap x₀ d r η, ∀ ω, W h z ω ≠ 0 →
      inner ℝ (z + d • x₀) (launch euclidG z ω) ^ 2 ≤ S ^ 2 * h)
    (hWm : Measurable fun p : E3 × Dir => W h p.1 p.2) (hB0 : 0 ≤ B)
    (hWb : ∀ z ω, |W h z ω| ≤ B) {N : (E3 → ℝ) → ℝ} (hN : ∀ F, 0 ≤ N F)
    (hJ3 : ∀ F : E3 → ℝ, Measurable F → (∃ m, ∀ z, |F z| ≤ m) →
      (∀ z ∉ lensCap x₀ d r η, F z = 0) →
        κ * N F ≤ (h ^ 3)⁻¹ * capForm euclidG euclidDg r₀ R x₀ d r η W h F)
    (DΦ : E6 → ℝ → E6 →L[ℝ] E6) {w : E3 → E3} (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m)
    (hws : ∀ z ∉ lensCap x₀ d r η, w z = 0)
    (hJ2c : |(h ^ 3)⁻¹ * (wVecCapForm DΦ R x₀ d r η W h w -
        wVecCapForm flatWeight R x₀ d r η W h w)| ≤ C * (√η + √h) * ∑ i, N fun z => w z i)
    (hsmall : C * (√η + √h) ≤ κ / 2) :
    κ / 2 * ∑ i, N (fun z => w z i) ≤ (h ^ 3)⁻¹ * wVecCapForm DΦ R x₀ d r η W h w := by
  have h1 := wVecCapForm_absorb hh hR hrR hx hd hr₀ hρ hcl hW hWm hB0 hWb hJ3 DΦ hwm hwb hws hJ2c
  have hS : 0 ≤ ∑ i, N (fun z => w z i) := Finset.sum_nonneg fun i _ => hN _
  nlinarith

end MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D
