/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D

/-!
# Isakov's jump-interface argument via monotonicity: one singular solution (AH86, rung 2)

Rung 1 (`IsakovJumpInterfaceLinfCalderon3D`) packaged Isakov's contradiction with a pointwise
hypothesis `c |∇Φ(· - y)|² ≤ σ (γ₁ - γ₂) ∇G₁ · ∇G₂` on `D₁` near `x₀`. That hypothesis is not
satisfied by the real Green functions in general: inside `D₁` the transmitted field `∇G₁` is a
multiple of `∇Φ` plus a curvature error that is not lower order in energy. This file replaces it by
the monotonicity route, which needs only the singular solution `G₂(·, y)` of `γ₂`, and `γ₂ = 1`
near `x₀ ∉ D̄₂`, so `G₂ = Φ(· - y) + V_y` with a correction of bounded energy.

Equal Dirichlet-to-Neumann maps give, for every `γ₂`-solution `u` (Dirichlet principle):
`∫ (γ₂/γ₁)(γ₁ - γ₂) |∇u|² ≤ 0 ≤ ∫ (γ₁ - γ₂) |∇u|²`. Runge approximation passes them to
`u = G₂(·, y)` on a set `S ⊇ supp (γ₁ - γ₂)` with `y ∉ S̄`.

* `gradFund`, `norm_gradFund_sq`, `hasFDerivAt_fundSol_sub`: the explicit gradient
  `∇Φ(x - y) = -(x - y)/(4π|x - y|³)` and `|∇Φ(x - y)|² = singKernel y x`.
* `monotone_core`: the one-set estimate `δ' ∫_A |E|² ≤ N` from a signed monotonicity inequality.
* `near_energy_lower`: `blowConst κ / t ≤ 2 ∫_A |E|² + 2M` for `E = ∇Φ(· - y) + V`.
* `IsakovNearFarData`: everything except the two monotonicity inequalities.
* `isakov_monotone_exclusion`: those data plus the two inequalities for all poles are impossible,
  for either sign of the jump.
* `newtonianNearFarData`: **satisfiability check** — for the unit ball `D₁`, `γ₁ = 2` on it,
  `γ₂ = 1`, and the genuine Newtonian kernel (`V = 0`, poles `(1 + s) x₀`), every field of
  `IsakovNearFarData` holds. `newtonian_violates_monotone` then shows (correctly) that the second
  monotonicity inequality must fail for it: these two conductivities have different DtN maps.

## Not proved here
Constructing `G₂ = Φ + V` for general `γ₂` with the energy bound, the Runge step, the Dirichlet
principle form of the inequalities from equal DtN maps, and the topology step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovMonotonicityExclusion3D

open MeasureTheory Filter Topology Metric Set Real
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D

/-! ### The explicit gradient of the Newtonian kernel -/

/-- `∇Φ(x - y) = -(x - y) / (4π |x - y|³)`. -/
def gradFund (y x : R3) : R3 := (-((4 * π)⁻¹ * (‖x - y‖ ^ 3)⁻¹)) • (x - y)

theorem norm_gradFund_sq (y x : R3) : ‖gradFund y x‖ ^ 2 = singKernel y x := by
  unfold gradFund singKernel
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have h0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  field_simp
  ring

theorem singKernel_le_of_le {y x : R3} {d : ℝ} (hd : 0 < d) (h : d ≤ ‖x - y‖) :
    singKernel y x ≤ 1 / (16 * π ^ 2 * d ^ 4) := by
  unfold singKernel
  apply one_div_le_one_div_of_le (by positivity)
  have : d ^ 4 ≤ ‖x - y‖ ^ 4 := pow_le_pow_left₀ hd.le h 4
  nlinarith [sq_nonneg π, Real.pi_pos]

theorem measurable_singKernel (y : R3) : Measurable (singKernel y) := by
  unfold singKernel; fun_prop

/-- `gradFund y x` is the gradient of `x ↦ Φ(x - y)`: its derivative is `⟪gradFund y x, ·⟫`. -/
theorem hasFDerivAt_fundSol_sub {y x : R3} (hxy : x ≠ y) :
    HasFDerivAt (fun z => fundSol (z - y)) (innerSL ℝ (gradFund y x)) x := by
  have hx : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h := (hasFDerivAt_fundSol hx).comp x ((hasFDerivAt_id x).sub_const y)
  have h0 : 0 < ‖x - y‖ := norm_pos_iff.mpr hx
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    gradFund, inner_smul_left, Real.sqrt_sq h0.le, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, two_smul, add_apply, conj_trivial]
  field_simp
  ring

/-! ### The one-set estimate -/

/-- From `∫_S σ ω F ≤ 0` with `σ ω ≥ δ'` on `A ⊆ S` and `∫_{S \ A} |ω| F ≤ N` (`F ≥ 0`), get
`δ' ∫_A F ≤ N`. -/
theorem monotone_core {S A : Set R3} (hA : MeasurableSet A) (hAS : A ⊆ S) {σ δ' N : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ω F : R3 → ℝ) (hF0 : ∀ x, 0 ≤ F x)
    (hF : IntegrableOn F S) (hωF : IntegrableOn (fun x => ω x * F x) S)
    (hsign : ∫ x in S, σ * (ω x * F x) ≤ 0) (hnear : ∀ x ∈ A, δ' ≤ σ * ω x)
    (hfar : ∫ x in S \ A, |ω x| * F x ≤ N) : δ' * ∫ x in A, F x ≤ N := by
  have hσωF : IntegrableOn (fun x => σ * (ω x * F x)) S := hωF.const_mul σ
  have hsplit : ∫ x in S, σ * (ω x * F x) =
      (∫ x in A, σ * (ω x * F x)) + ∫ x in S \ A, σ * (ω x * F x) := by
    rw [← integral_inter_add_sdiff hA hσωF, inter_eq_right.mpr hAS]
  have hnearI : δ' * ∫ x in A, F x ≤ ∫ x in A, σ * (ω x * F x) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hF.mono_set hAS).const_mul δ') (hσωF.mono_set hAS) hA
      fun x hx => ?_
    have := mul_le_mul_of_nonneg_right (hnear x hx) (hF0 x)
    linarith
  have habs : (fun x => |σ * (ω x * F x)|) = fun x => |ω x| * F x := by
    funext x; rcases hσ with rfl | rfl <;> simp [abs_mul, abs_of_nonneg (hF0 x)]
  have hfarI : -N ≤ ∫ x in S \ A, σ * (ω x * F x) := by
    have h1 := abs_integral_le_integral_abs (μ := volume.restrict (S \ A))
      (f := fun x => σ * (ω x * F x))
    rw [habs] at h1
    linarith [neg_abs_le (∫ x in S \ A, σ * (ω x * F x))]
  linarith

/-! ### Blow-up of the energy of `∇Φ + V` -/

/-- **Near-energy lower bound.** If `A` is corkscrew at `x₀`, the pole `y` is at distance
`t ∈ (0, r₀]`, `E = ∇Φ(· - y) + V` on `A` and `∫_A |V|² ≤ M`, then
`blowConst κ / t ≤ 2 ∫_A |E|² + 2 M`. -/
theorem near_energy_lower {A : Set R3} {x₀ y : R3} {κ r₀ M : ℝ} (hM : 0 ≤ M)
    (hcork : IsCorkscrewAt A x₀ κ r₀) (ht : 0 < dist y x₀) (htr : dist y x₀ ≤ r₀)
    (E V : R3 → R3) (hEV : ∀ x ∈ A, E x = gradFund y x + V x) (hA : MeasurableSet A)
    (hE : IntegrableOn (fun x => ‖E x‖ ^ 2) A)
    (hV : ∫⁻ x in A, ENNReal.ofReal (‖V x‖ ^ 2) ≤ ENNReal.ofReal M) :
    blowConst κ / dist y x₀ ≤ 2 * (∫ x in A, ‖E x‖ ^ 2) + 2 * M := by
  have hpt : ∀ x ∈ A, ENNReal.ofReal (singKernel y x) ≤
      2 * ENNReal.ofReal (‖E x‖ ^ 2) + 2 * ENNReal.ofReal (‖V x‖ ^ 2) := by
    intro x hx
    rw [← norm_gradFund_sq, show gradFund y x = E x - V x by rw [hEV x hx]; abel]
    have h1 : ‖E x - V x‖ ^ 2 ≤ 2 * ‖E x‖ ^ 2 + 2 * ‖V x‖ ^ 2 := by
      nlinarith [norm_sub_le (E x) (V x), norm_nonneg (E x), norm_nonneg (V x),
        norm_nonneg (E x - V x), sq_nonneg (‖E x‖ - ‖V x‖)]
    calc ENNReal.ofReal (‖E x - V x‖ ^ 2) ≤ ENNReal.ofReal (2 * ‖E x‖ ^ 2 + 2 * ‖V x‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal h1
      _ = 2 * ENNReal.ofReal (‖E x‖ ^ 2) + 2 * ENNReal.ofReal (‖V x‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hlow := singKernel_lintegral_lower hcork ht htr
  have hup : ∫⁻ x in A, ENNReal.ofReal (singKernel y x) ≤
      2 * (∫⁻ x in A, ENNReal.ofReal (‖E x‖ ^ 2)) + 2 * ENNReal.ofReal M := by
    calc ∫⁻ x in A, ENNReal.ofReal (singKernel y x)
        ≤ ∫⁻ x in A, (2 * ENNReal.ofReal (‖E x‖ ^ 2) + 2 * ENNReal.ofReal (‖V x‖ ^ 2)) :=
          setLIntegral_mono' hA hpt
      _ = 2 * (∫⁻ x in A, ENNReal.ofReal (‖E x‖ ^ 2)) +
            2 * ∫⁻ x in A, ENNReal.ofReal (‖V x‖ ^ 2) := by
          rw [lintegral_add_left'
              ((hE.aestronglyMeasurable.aemeasurable.ennreal_ofReal).const_mul 2),
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ _ := by gcongr
  have hEfin : ∫⁻ x in A, ENNReal.ofReal (‖E x‖ ^ 2) ≠ ⊤ := hE.lintegral_lt_top.ne
  have hEeq : ∫ x in A, ‖E x‖ ^ 2 = (∫⁻ x in A, ENNReal.ofReal (‖E x‖ ^ 2)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
      hE.aestronglyMeasurable
  have h2E : 2 * (∫⁻ x in A, ENNReal.ofReal (‖E x‖ ^ 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hEfin
  have h2M : 2 * ENNReal.ofReal M ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hRfin : 2 * (∫⁻ x in A, ENNReal.ofReal (‖E x‖ ^ 2)) + 2 * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨h2E, h2M⟩
  have := ENNReal.toReal_mono hRfin (hlow.trans hup)
  rw [ENNReal.toReal_ofReal (div_nonneg (blowConst_pos hcork.1).le ht.le),
    ENNReal.toReal_add h2E h2M,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at this
  rw [hEeq]
  simpa using this

/-! ### The packaged exclusion step -/

/-- Everything Isakov's monotonicity argument uses at a point `x₀ ∈ ∂D₁ \ D̄₂`, except the two
monotonicity inequalities. `S` is the set the inequalities integrate over (it contains the support
of `γ₁ - γ₂` and stays away from the poles), `E y = ∇G₂(·, y)` and on `D₁ ∩ B(x₀, r)`,
`E y = ∇Φ(· - y) + V y` with `∫ |V y|² ≤ M`. The jump `σ (γ₁ - γ₂) ≥ δ` has a fixed sign
`σ = ±1` near `x₀` only. -/
structure IsakovNearFarData (S D₁ : Set R3) (γ₁ γ₂ : R3 → ℝ) (x₀ : R3) where
  P : Set R3
  E : R3 → R3 → R3
  V : R3 → R3 → R3
  r : ℝ
  δ : ℝ
  lam : ℝ
  Lam : ℝ
  M : ℝ
  σ : ℝ
  hr : 0 < r
  hδ : 0 < δ
  hlam : 0 < lam
  hM : 0 ≤ M
  hσ : σ = 1 ∨ σ = -1
  hS : MeasurableSet S
  hsub : D₁ ∩ ball x₀ r ⊆ S
  hγ₁ : ∀ x ∈ S, lam ≤ γ₁ x ∧ γ₁ x ≤ Lam
  hγ₂ : ∀ x ∈ S, lam ≤ γ₂ x ∧ γ₂ x ≤ Lam
  hm₁ : AEStronglyMeasurable γ₁ (volume.restrict S)
  hm₂ : AEStronglyMeasurable γ₂ (volume.restrict S)
  hjump : ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - γ₂ x)
  hacc : ∀ ε > 0, ∃ y ∈ P, 0 < dist y x₀ ∧ dist y x₀ < ε
  hEV : ∀ y ∈ P, ∀ x ∈ D₁ ∩ ball x₀ r, E y x = gradFund y x + V y x
  hint : ∀ y ∈ P, IntegrableOn (fun x => ‖E y x‖ ^ 2) S
  hcorr : ∀ y ∈ P, dist y x₀ < r →
    ∫⁻ x in D₁ ∩ ball x₀ r, ENNReal.ofReal (‖V y x‖ ^ 2) ≤ ENNReal.ofReal M
  hfar : ∀ y ∈ P, dist y x₀ < r →
    ∫ x in S \ (D₁ ∩ ball x₀ r), |γ₁ x - γ₂ x| * ‖E y x‖ ^ 2 ≤ M

namespace IsakovNearFarData

variable {S D₁ : Set R3} {γ₁ γ₂ : R3 → ℝ} {x₀ : R3} (Dt : IsakovNearFarData S D₁ γ₁ γ₂ x₀)

theorem integrable_diff (y : R3) (hy : y ∈ Dt.P) :
    IntegrableOn (fun x => (γ₁ x - γ₂ x) * ‖Dt.E y x‖ ^ 2) S := by
  refine (Dt.hint y hy).bdd_mul (c := 2 * |Dt.Lam|) (Dt.hm₁.sub Dt.hm₂) ?_
  filter_upwards [ae_restrict_mem Dt.hS] with x hx
  obtain ⟨a1, a2⟩ := Dt.hγ₁ x hx; obtain ⟨b1, b2⟩ := Dt.hγ₂ x hx
  have := Dt.hlam
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [le_abs_self Dt.Lam]

theorem integrable_ratio (y : R3) (hy : y ∈ Dt.P) :
    IntegrableOn (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖Dt.E y x‖ ^ 2) S := by
  have h := (Dt.integrable_diff y hy).bdd_mul (c := |Dt.Lam| / Dt.lam)
    ((Dt.hm₂.aemeasurable.div Dt.hm₁.aemeasurable).aestronglyMeasurable) ?_
  · refine h.congr (Eventually.of_forall fun x => ?_); simp only [Pi.div_apply]; ring
  filter_upwards [ae_restrict_mem Dt.hS] with x hx
  obtain ⟨a1, a2⟩ := Dt.hγ₁ x hx; obtain ⟨b1, b2⟩ := Dt.hγ₂ x hx
  have hl := Dt.hlam
  have hg1 : 0 < γ₁ x := hl.trans_le a1
  rw [Real.norm_eq_abs, Pi.div_apply, abs_of_pos (div_pos (hl.trans_le b1) hg1),
    div_le_div_iff₀ hg1 hl]
  nlinarith [le_abs_self Dt.Lam]

/-- The single estimate both jump signs reduce to: `δ' ∫_{D₁ ∩ B} |∇G₂|² ≤ N` for every pole
close to `x₀`, when both monotonicity inequalities hold. -/
theorem near_energy_upper (hne : (D₁ ∩ ball x₀ Dt.r).Nonempty) (hD₁ : MeasurableSet D₁)
    (hpos : ∀ y ∈ Dt.P, 0 ≤ ∫ x in S, (γ₁ x - γ₂ x) * ‖Dt.E y x‖ ^ 2)
    (hneg : ∀ y ∈ Dt.P, ∫ x in S, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖Dt.E y x‖ ^ 2 ≤ 0) :
    ∃ δ' > 0, ∃ N : ℝ, ∀ y ∈ Dt.P, dist y x₀ < Dt.r →
      δ' * ∫ x in D₁ ∩ ball x₀ Dt.r, ‖Dt.E y x‖ ^ 2 ≤ N := by
  have hA : MeasurableSet (D₁ ∩ ball x₀ Dt.r) := hD₁.inter measurableSet_ball
  obtain ⟨p, hp⟩ := hne
  have hl := Dt.hlam
  have hLam : 0 < Dt.Lam := hl.trans_le ((Dt.hγ₁ p (Dt.hsub hp)).1.trans (Dt.hγ₁ p (Dt.hsub hp)).2)
  rcases Dt.hσ with hσ | hσ
  · -- `γ₁ > γ₂` near `x₀`: use `∫ (γ₂/γ₁)(γ₁ - γ₂)|∇G₂|² ≤ 0`
    refine ⟨Dt.δ * Dt.lam / Dt.Lam, by have := Dt.hδ; positivity, Dt.Lam / Dt.lam * Dt.M,
      fun y hy hyr => ?_⟩
    refine monotone_core hA Dt.hsub (Or.inl rfl) (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x))
      (fun x => ‖Dt.E y x‖ ^ 2) (fun x => by positivity) (Dt.hint y hy)
      (Dt.integrable_ratio y hy)
      (by simpa [one_mul, mul_assoc] using hneg y hy) (fun x hx => ?_) ?_
    · obtain ⟨a1, a2⟩ := Dt.hγ₁ x (Dt.hsub hx); obtain ⟨b1, b2⟩ := Dt.hγ₂ x (Dt.hsub hx)
      have hj := Dt.hjump x hx; rw [hσ, one_mul] at hj; rw [one_mul]
      have hg1 : 0 < γ₁ x := hl.trans_le a1
      have hq : Dt.lam / Dt.Lam ≤ γ₂ x / γ₁ x := by
        rw [div_le_div_iff₀ hLam hg1]; nlinarith
      calc Dt.δ * Dt.lam / Dt.Lam = (Dt.lam / Dt.Lam) * Dt.δ := by ring
        _ ≤ γ₂ x / γ₁ x * (γ₁ x - γ₂ x) :=
          mul_le_mul hq hj Dt.hδ.le (div_nonneg (hl.le.trans b1) hg1.le)
    · have hint' : IntegrableOn (fun x => |γ₁ x - γ₂ x| * ‖Dt.E y x‖ ^ 2) S :=
        ((Dt.integrable_diff y hy).abs).congr (Eventually.of_forall fun x => by
          simp [abs_mul])
      calc ∫ x in S \ (D₁ ∩ ball x₀ Dt.r), |γ₂ x / γ₁ x * (γ₁ x - γ₂ x)| * ‖Dt.E y x‖ ^ 2
          ≤ ∫ x in S \ (D₁ ∩ ball x₀ Dt.r), Dt.Lam / Dt.lam * (|γ₁ x - γ₂ x| * ‖Dt.E y x‖ ^ 2) := by
            refine setIntegral_mono_on ?_ ((hint'.mono_set sdiff_subset).const_mul _)
              (Dt.hS.diff hA) fun x hx => ?_
            · exact (IntegrableOn.mono_set (Dt.integrable_ratio y hy).abs sdiff_subset).congr
                (Eventually.of_forall fun x => by simp [abs_mul])
            · obtain ⟨a1, a2⟩ := Dt.hγ₁ x hx.1; obtain ⟨b1, b2⟩ := Dt.hγ₂ x hx.1
              have hg1 : 0 < γ₁ x := hl.trans_le a1
              rw [abs_mul, abs_of_pos (div_pos (hl.trans_le b1) hg1), ← mul_assoc]
              gcongr
        _ ≤ Dt.Lam / Dt.lam * Dt.M := by
            rw [integral_const_mul]; gcongr; exact Dt.hfar y hy hyr
  · -- `γ₁ < γ₂` near `x₀`: use `0 ≤ ∫ (γ₁ - γ₂)|∇G₂|²`
    refine ⟨Dt.δ, Dt.hδ, Dt.M, fun y hy hyr => ?_⟩
    refine monotone_core hA Dt.hsub (Or.inr rfl) (fun x => γ₁ x - γ₂ x)
      (fun x => ‖Dt.E y x‖ ^ 2) (fun x => by positivity) (Dt.hint y hy) (Dt.integrable_diff y hy)
      ?_ (fun x hx => by have := Dt.hjump x hx; rwa [hσ] at this) (Dt.hfar y hy hyr)
    rw [integral_const_mul]; linarith [hpos y hy]

end IsakovNearFarData

/-- **Isakov's exclusion step, monotonicity form.** If `D₁` is corkscrew at `x₀` (aperture
`≤ 1`), `IsakovNearFarData` holds at `x₀`, and both monotonicity inequalities hold for the
singular solutions at every pole, we have a contradiction, whichever the sign of the jump. -/
theorem isakov_monotone_exclusion {S D₁ : Set R3} {γ₁ γ₂ : R3 → ℝ} {x₀ : R3} {κ r₀ : ℝ}
    (hD₁ : MeasurableSet D₁) (hcork : IsCorkscrewAt D₁ x₀ κ r₀) (hκ : κ ≤ 1)
    (Dt : IsakovNearFarData S D₁ γ₁ γ₂ x₀)
    (hpos : ∀ y ∈ Dt.P, 0 ≤ ∫ x in S, (γ₁ x - γ₂ x) * ‖Dt.E y x‖ ^ 2)
    (hneg : ∀ y ∈ Dt.P, ∫ x in S, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖Dt.E y x‖ ^ 2 ≤ 0) : False := by
  set A := D₁ ∩ ball x₀ Dt.r
  have hA : MeasurableSet A := hD₁.inter measurableSet_ball
  have hcA := hcork.inter_ball hκ Dt.hr
  obtain ⟨hκ0, hr₀', hc⟩ := hcA
  have hne : A.Nonempty := by
    obtain ⟨z, -, hz⟩ := hc _ hr₀' le_rfl
    exact ⟨z, hz (mem_ball_self (by positivity))⟩
  obtain ⟨δ', hδ', N, hN⟩ := Dt.near_energy_upper hne hD₁ hpos hneg
  have hB := blowConst_pos hκ0
  set K := 2 * (N / δ') + 2 * Dt.M with hK
  have hε : 0 < min (min Dt.r (min r₀ (Dt.r / 2))) (blowConst κ / (|K| + 1)) :=
    lt_min (lt_min Dt.hr hr₀') (by positivity)
  obtain ⟨y, hyP, ht, htε⟩ := Dt.hacc _ hε
  have htr : dist y x₀ < Dt.r := htε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htr₀ : dist y x₀ ≤ min r₀ (Dt.r / 2) :=
    (htε.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have htB : dist y x₀ < blowConst κ / (|K| + 1) := htε.trans_le (min_le_right _ _)
  have hlow := near_energy_lower Dt.hM ⟨hκ0, hr₀', hc⟩ ht htr₀ (Dt.E y) (Dt.V y) (Dt.hEV y hyP) hA
    ((Dt.hint y hyP).mono_set Dt.hsub) (Dt.hcorr y hyP htr)
  have hup := hN y hyP htr
  have hEA : ∫ x in A, ‖Dt.E y x‖ ^ 2 ≤ N / δ' := by rw [le_div_iff₀ hδ']; linarith
  have h1 : blowConst κ / dist y x₀ ≤ K := by rw [hK]; linarith
  have h2 : |K| + 1 < blowConst κ / dist y x₀ := by
    rw [lt_div_iff₀ ht]; rw [lt_div_iff₀ (by positivity)] at htB; linarith
  linarith [le_abs_self K]

/-! ### Satisfiability check with the genuine Newtonian kernel -/

/-- Poles `(1 + s) x₀`, `0 < s < 1/4`, approaching `x₀` from outside the unit ball. -/
def outerPoles (x₀ : R3) : Set R3 := {y | ∃ s : ℝ, 0 < s ∧ s < 1 / 4 ∧ y = (1 + s) • x₀}

theorem dist_outerPole {x₀ : R3} (hx₀ : ‖x₀‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    dist ((1 + s) • x₀) x₀ = s := by
  rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs, hx₀, mul_one]

/-- A pole `(1 + s) x₀` is at distance `> s` from every point of the open unit ball. -/
theorem le_norm_sub_outerPole {x₀ x : R3} (hx₀ : ‖x₀‖ = 1) {s : ℝ} (hs : 0 ≤ s)
    (hx : x ∈ ball (0 : R3) 1) : s ≤ ‖x - (1 + s) • x₀‖ := by
  rw [mem_ball_zero_iff] at hx
  have hy : ‖(1 + s) • x₀‖ = 1 + s := by
    rw [norm_smul, hx₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have := norm_sub_norm_le ((1 + s) • x₀) x
  rw [norm_sub_rev] at this
  linarith

/-- The far constant: `|B₁| / (16π² (3/4)⁴)`. -/
def newtonFarConst : ℝ := unitBallVol * (1 / (16 * π ^ 2 * (3 / 4 : ℝ) ^ 4))

/-- **Satisfiability check.** For `D₁ = S` the open unit ball, `γ₁ = 2`, `γ₂ = 1` on it, a point
`x₀` of the unit sphere, and the genuine Newtonian kernel `E y = ∇Φ(· - y)` (so `V = 0`) with
poles `(1 + s) x₀`, every field of `IsakovNearFarData` holds. -/
def newtonianNearFarData {x₀ : R3} (hx₀ : ‖x₀‖ = 1) :
    IsakovNearFarData (ball (0 : R3) 1) (ball (0 : R3) 1) (fun _ => 2) (fun _ => 1) x₀ where
  P := outerPoles x₀
  E := gradFund
  V := fun _ _ => 0
  r := 1
  δ := 1
  lam := 1
  Lam := 2
  M := newtonFarConst
  σ := 1
  hr := one_pos
  hδ := one_pos
  hlam := one_pos
  hM := by have := unitBallVol_pos; unfold newtonFarConst; positivity
  hσ := Or.inl rfl
  hS := measurableSet_ball
  hsub := inter_subset_left
  hγ₁ := fun _ _ => ⟨by norm_num, le_rfl⟩
  hγ₂ := fun _ _ => ⟨le_rfl, by norm_num⟩
  hm₁ := aestronglyMeasurable_const
  hm₂ := aestronglyMeasurable_const
  hjump := fun _ _ => by norm_num
  hacc := fun ε hε => by
    refine ⟨(1 + min ε (1 / 4) / 2) • x₀, ⟨min ε (1 / 4) / 2, by positivity, ?_, rfl⟩, ?_, ?_⟩
    · linarith [min_le_right ε (1 / 4)]
    · rw [dist_outerPole hx₀ (by positivity)]; positivity
    · rw [dist_outerPole hx₀ (by positivity)]; linarith [min_le_left ε (1 / 4), lt_min hε
        (by norm_num : (0 : ℝ) < 1 / 4)]
  hEV := fun _ _ _ _ => by simp
  hint := fun y hy => by
    obtain ⟨s, hs, -, rfl⟩ := hy
    refine Measure.integrableOn_of_bounded (M := 1 / (16 * π ^ 2 * s ^ 4)) measure_ball_lt_top.ne
      ?_ ?_
    · simp_rw [norm_gradFund_sq]; exact (measurable_singKernel _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [norm_gradFund_sq, Real.norm_eq_abs, abs_of_nonneg (singKernel_nonneg _ _)]
      exact singKernel_le_of_le hs (le_norm_sub_outerPole hx₀ hs.le hx)
  hcorr := fun _ _ _ => by simp
  hfar := fun y hy _ => by
    obtain ⟨s, hs, hs4, rfl⟩ := hy
    have hd : ∀ x ∈ ball (0 : R3) 1 \ (ball (0 : R3) 1 ∩ ball x₀ 1),
        |(2 : ℝ) - 1| * ‖gradFund ((1 + s) • x₀) x‖ ^ 2 ≤ 1 / (16 * π ^ 2 * (3 / 4 : ℝ) ^ 4) := by
      intro x hx
      have hx1 : 1 ≤ dist x x₀ := by
        by_contra h; exact hx.2 ⟨hx.1, mem_ball.mpr (not_le.mp h)⟩
      have h34 : 3 / 4 ≤ ‖x - (1 + s) • x₀‖ := by
        rw [← dist_eq_norm]
        have := dist_triangle x ((1 + s) • x₀) x₀
        rw [dist_outerPole hx₀ hs.le] at this
        linarith
      rw [norm_gradFund_sq, show |(2 : ℝ) - 1| = 1 by norm_num, one_mul]
      exact singKernel_le_of_le (by norm_num) h34
    have hm : MeasurableSet (ball (0 : R3) 1 \ (ball (0 : R3) 1 ∩ ball x₀ 1)) :=
      measurableSet_ball.diff (measurableSet_ball.inter measurableSet_ball)
    have hfin : volume (ball (0 : R3) 1 \ (ball (0 : R3) 1 ∩ ball x₀ 1)) ≠ ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne
    calc ∫ x in ball (0 : R3) 1 \ (ball (0 : R3) 1 ∩ ball x₀ 1),
          |(2 : ℝ) - 1| * ‖gradFund ((1 + s) • x₀) x‖ ^ 2
        ≤ ∫ _ in ball (0 : R3) 1 \ (ball (0 : R3) 1 ∩ ball x₀ 1),
            1 / (16 * π ^ 2 * (3 / 4 : ℝ) ^ 4) := by
          refine setIntegral_mono_on ?_ (integrableOn_const hfin) hm hd
          refine Measure.integrableOn_of_bounded hfin ?_
            (M := 1 / (16 * π ^ 2 * (3 / 4 : ℝ) ^ 4)) ?_
          · simp_rw [norm_gradFund_sq]
            exact ((measurable_singKernel _).const_mul _).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem hm] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hd x hx
      _ = volume.real (ball (0 : R3) 1 \ (ball (0 : R3) 1 ∩ ball x₀ 1)) *
            (1 / (16 * π ^ 2 * (3 / 4 : ℝ) ^ 4)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ newtonFarConst := by
          unfold newtonFarConst unitBallVol
          gcongr
          rw [measureReal_def]
          exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono sdiff_subset)

/-- With the real Newtonian kernel the first monotonicity inequality holds
(`∫ (γ₁ - γ₂)|∇Φ|² ≥ 0` for `γ₁ = 2 > 1 = γ₂`), so `isakov_monotone_exclusion` forces the
second one to fail at some pole: correct, since these conductivities have different DtN maps.
This shows the exclusion is driven by the monotonicity inequality, not by the other fields. -/
theorem newtonian_violates_monotone {x₀ : R3} (hx₀ : ‖x₀‖ = 1) :
    ¬ ∀ y ∈ outerPoles x₀, ∫ x in ball (0 : R3) 1,
      (1 : ℝ) / 2 * (2 - 1) * ‖gradFund y x‖ ^ 2 ≤ 0 := by
  intro hneg
  exact isakov_monotone_exclusion measurableSet_ball (isCorkscrewAt_ball hx₀) (by norm_num)
    (newtonianNearFarData hx₀)
    (fun y _ => setIntegral_nonneg measurableSet_ball fun x _ => by positivity) hneg

/-- The witness is not vacuous: the second monotonicity integral is strictly positive at every
outer pole (direct computation, independent of the exclusion theorem). -/
theorem newtonian_monotone_integral_pos {x₀ : R3} (hx₀ : ‖x₀‖ = 1) {y : R3}
    (hy : y ∈ outerPoles x₀) :
    0 < ∫ x in ball (0 : R3) 1, (1 : ℝ) / 2 * (2 - 1) * ‖gradFund y x‖ ^ 2 := by
  have hint : IntegrableOn (fun x => ‖gradFund y x‖ ^ 2) (ball (0 : R3) 1) :=
    (newtonianNearFarData hx₀).hint y hy
  obtain ⟨s, hs, -, rfl⟩ := hy
  rw [integral_const_mul]
  refine mul_pos (by norm_num) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hint]
  have hsupp : ball (0 : R3) 1 ⊆ Function.support fun x => ‖gradFund ((1 + s) • x₀) x‖ ^ 2 := by
    intro x hx
    rw [Function.mem_support, norm_gradFund_sq]
    have hpos := hs.trans_le (le_norm_sub_outerPole hx₀ hs.le hx)
    unfold singKernel; positivity
  rw [inter_eq_right.mpr hsupp]
  exact measure_ball_pos _ _ one_pos

end MathlibExt.Analysis.Scattering.IsakovMonotonicityExclusion3D
