/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

/-!
# Conformal outer-shell rigidity with a polynomially growing stability constant (BR-12c)

`ConformalOuterShellLayerPeeling3D` proves rigidity of a conformal pair `g₂ = e^{2f} g₁` on the
outer shell from `ScalarCollarHolderStability`, whose constant `K₀` does not depend on the depth `δ`
of the collar. Here the constant may grow like `K₀ δ^{-m}`: the order-`k` vanishing of `g₂ - g₁` at
the sphere where peeling stopped makes the nonlinear remainder small enough to absorb any loss
`m < (2k - 1) α - k`.

## Main results

* `norm_le_mul_pow_of_vanishing`: a `C^k` field that vanishes for `‖z‖ ≥ r_c` with `‖D^k h‖ ≤ Λ`
  satisfies `‖h z‖ ≤ Λ (r_c - ‖z‖)^k`.
* `nonlinear_collar_absorption_polyLoss_3D`: the absorption step of
  `nonlinear_collar_absorption_holder_3D` with stability constant `K₀ δ^{-m}`, for
  `m < α + κ (2 α θ - 1)` when `‖g₂ - g₁‖ ≤ T δ^κ` on the collar.
* `ScalarCollarPolyStability` and `scalarCollarPolyStability_of_holder`: the weakened hypothesis,
  implied by the old one with `m = 0`.
* `conditional_conformal_outer_shell_rigidity_polyLoss_3D`: the rigidity theorem.

## What is assumed, and what this does not do

The estimate is still assumed, and still in the sup norm **up to the inner edge** of the collar
swept by the rays whose data it uses. Only the dependence of the constant on `δ` is relaxed. The
inner-edge requirement cannot be dropped by the same argument: the remainder on a ray of depth `δ`
involves `g₂ - g₁` on the whole collar, so an estimate on the outer half `[r - δ/2, r]` only gives
`sup_{outer half} ≤ ε(δ) sup_{collar}`, which forces vanishing to infinite order at `S_r` and not
vanishing on a layer (for example `exp(-p log²(r - ‖z‖))` obeys that recursion). The weighted norms
of Uhlmann and Vasy degenerate exactly at the inner edge, so this module does not bridge their
estimate either. The assumption is about the known metric `g₁` alone and is not proved here for
any metric without a sign condition.

## References

No mathematical novelty is claimed; the absorption argument is that of Stefanov–Uhlmann–Vasy.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*,
  J. Amer. Math. Soc. 29 (2016), 299–332.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds DerivLipschitz IsUnitShellGeodesic3D IsCollarRay3D
    LinearCollarStability SameCollarTravelTimes norm₁ norm₂ quadConst lipConst srcConst
    convexConst collar_ray_remainder collar_ray_duration collar_taylor_smallness_3D
    continuous_norm_of_contDiff form_norm_sub_le_of_eq)
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D

/-! ## Vanishing to order `k` -/

/-- The derivative of a `C¹` field that vanishes for `‖z‖ ≥ r_c` vanishes there too. -/
lemma fderiv_eq_zero_of_vanishing_C1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E3 → F} (hh : ContDiff ℝ 1 h) {r_c : ℝ} (hr : 0 < r_c)
    (hvan : ∀ z, r_c ≤ ‖z‖ → h z = 0) {z : E3} (hz : r_c ≤ ‖z‖) : fderiv ℝ h z = 0 := by
  have hext : ∀ y : E3, r_c < ‖y‖ → fderiv ℝ h y = 0 := by
    intro y hy
    have hev : h =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with w hw
      exact hvan w hw.le
    rw [hev.fderiv_eq]; simp
  exact eq_zero_of_vanishing_outside (hh.continuous_fderiv one_ne_zero) hr hext hz

/-- **Taylor bound at a sphere of vanishing.** If `h ∈ C^k` vanishes for `‖z‖ ≥ r_c` and
`‖D^k h‖ ≤ Λ` for `‖z‖ ≥ ρ > 0`, then `‖h z‖ ≤ Λ (r_c - ‖z‖)^k` for `ρ ≤ ‖z‖ ≤ r_c`. -/
theorem norm_le_mul_pow_of_vanishing {k : ℕ} :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E3 → F} {r_c ρ Λ : ℝ},
      ContDiff ℝ k h → 0 < ρ → (∀ z, r_c ≤ ‖z‖ → h z = 0) →
      (∀ z, ρ ≤ ‖z‖ → ‖iteratedFDeriv ℝ k h z‖ ≤ Λ) →
      ∀ z, ρ ≤ ‖z‖ → ‖z‖ ≤ r_c → ‖h z‖ ≤ Λ * (r_c - ‖z‖) ^ k := by
  induction k with
  | zero =>
    intro F _ _ h r_c ρ Λ _ _ _ hΛ z hz _
    simpa [norm_iteratedFDeriv_zero] using hΛ z hz
  | succ k ih =>
    intro F _ _ h r_c ρ Λ hh hρ hvan hΛ z hz hz'
    have hz0 : 0 < ‖z‖ := hρ.trans_le hz
    have hr : 0 < r_c := hz0.trans_le hz'
    have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ z hz)
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hDc : ContDiff ℝ k (fderiv ℝ h) := hh.fderiv_right (by push_cast; exact le_rfl)
    have hD0 : ∀ w, r_c ≤ ‖w‖ → fderiv ℝ h w = 0 := fun w hw =>
      fderiv_eq_zero_of_vanishing_C1 hh1 hr hvan hw
    have hIH := ih (F := E3 →L[ℝ] F) hDc hρ hD0
      (fun w hw => by rw [norm_iteratedFDeriv_fderiv]; exact hΛ w hw)
    set d := r_c - ‖z‖ with hd
    have hd0 : 0 ≤ d := by linarith
    set c := r_c / ‖z‖ with hc
    have hc1 : 1 ≤ c := (one_le_div hz0).2 hz'
    set x := c • z with hx
    have hxn : ‖x‖ = r_c := by
      rw [hx, norm_smul, Real.norm_of_nonneg (by linarith), hc, div_mul_cancel₀ _ hz0.ne']
    have hseg : ∀ w ∈ segment ℝ z x, ‖z‖ ≤ ‖w‖ ∧ ‖w‖ ≤ r_c := by
      intro w hw
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
      have h1 : a • z + b • x = (a + b * c) • z := by rw [hx, smul_smul, ← add_smul]
      have h2 : 1 ≤ a + b * c := by nlinarith
      rw [h1, norm_smul, Real.norm_of_nonneg (by linarith)]
      constructor
      · nlinarith
      · have h3 : (a + b * c) * ‖z‖ = a * ‖z‖ + b * r_c := by
          rw [add_mul, mul_assoc, hc, div_mul_cancel₀ _ hz0.ne']
        rw [h3]; nlinarith
    have hbound : ∀ w ∈ segment ℝ z x, ‖fderiv ℝ h w‖ ≤ Λ * d ^ k := by
      intro w hw
      obtain ⟨h1, h2⟩ := hseg w hw
      refine (hIH w (hz.trans h1) h2).trans ?_
      gcongr
      linarith
    have hdiff : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ h w := fun w _ =>
      (hh1.differentiable one_ne_zero) w
    have hmvt := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
      (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
    have hxz : ‖x - z‖ = d := by
      have h1 : x - z = (c - 1) • z := by rw [hx, sub_smul, one_smul]
      rw [h1, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, hc,
        div_mul_cancel₀ _ hz0.ne']
    rw [hvan x hxn.ge, zero_sub, norm_neg, hxz] at hmvt
    calc ‖h z‖ ≤ Λ * d ^ k * d := hmvt
      _ = Λ * d ^ (k + 1) := by ring

/-! ## Absorption with a polynomially growing constant -/

/-- **Absorption of the nonlinear remainder with stability constant `K₀ δ^{-m}`.** As in
`nonlinear_collar_absorption_holder_3D`, but the stability constant may grow like `δ^{-m}` as the
collar gets thinner, provided `‖g₂ - g₁‖ ≤ T δ^κ` on the collar and `m < α + κ (2 α θ - 1)`. -/
theorem nonlinear_collar_absorption_polyLoss_3D {r₀ r_c c₀ C M₁ M K M₂ A θ α K₀ m T κ : ℝ}
    (hr₀ : r₀ < r_c) (hr : 0 < r_c) (hc₀ : 0 < c₀) (hC : 0 < C) (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M₁ * r_c < 1) (hA : 0 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hα : 0 < α) (hαθ : 1 ≤ 2 * θ * α) (hK₀ : 0 ≤ K₀) (hT : 0 ≤ T)
    (hm : m < α + κ * (2 * θ * α - 1)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < r_c ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ),
        CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁ → CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M →
        DerivLipschitz Dg₂ r_c K → (ContDiff ℝ 2 fun z => g₂ z - g₁ z) →
        (∀ z, r_c ≤ ‖z‖ → g₂ z = g₁ z) →
        (∀ z, r_c - δ ≤ ‖z‖ → norm₂ (fun z => g₂ z - g₁ z) z ≤ M₂) →
        (∀ z, r_c - δ ≤ ‖z‖ → ‖g₂ z - g₁ z‖ ≤ T * δ ^ κ) →
        SameCollarTravelTimes g₁ g₂ Dg₁ Dg₂ r₀ r_c δ →
        (∀ H, (∀ z, r_c - δ ≤ ‖z‖ → ‖g₂ z - g₁ z‖ ≤ H) →
          ∀ z, r_c - δ ≤ ‖z‖ → norm₁ (fun z => g₂ z - g₁ z) z ≤ A * H ^ θ) →
        LinearCollarStability g₁ g₂ Dg₁ r₀ r_c δ (K₀ * δ ^ (-m)) α →
        ∀ z, r_c - δ ≤ ‖z‖ → g₂ z = g₁ z := by
  have hκ' : 0 < convexConst c₀ C M₁ r_c := div_pos (by linarith) hC
  have hq : 0 ≤ quadConst c₀ C M K r_c := by unfold quadConst; positivity
  have hL : 0 ≤ lipConst c₀ M₁ M K r_c := by unfold lipConst; positivity
  set P := 2 * r_c / convexConst c₀ C M₁ r_c with hP
  have hP0 : 0 < P := by positivity
  set Q := 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2 * P * (1 + A) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set τ₀ := 1 / (4 * (lipConst c₀ M₁ M K r_c + 1)) with hτ₀
  have hτ₀0 : 0 < τ₀ := by positivity
  set e := 2 * θ * α - 1 with he
  have he0 : 0 ≤ e := by linarith
  set p := α + κ * e - m with hp
  have hp0 : 0 < p := by linarith
  set W := K₀ * Q ^ α * T ^ e with hW
  -- the conditions on `δ` hold for all small `δ > 0`
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), P * δ < τ₀ ^ 2 ∧ M₂ / 2 * δ ^ 2 < 1 ∧ δ < r_c ∧
      δ < r_c - r₀ ∧ W * δ ^ p < 1 / 2 := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
    · exact ContinuousAt.eventually_lt (f := fun δ => P * δ) (by fun_prop) continuousAt_const
        (by simp only [mul_zero]; positivity)
    · exact ContinuousAt.eventually_lt (f := fun δ => M₂ / 2 * δ ^ 2) (by fun_prop)
        continuousAt_const (by simp)
    · exact gt_mem_nhds hr
    · exact gt_mem_nhds (by linarith)
    · have hc : Continuous fun δ : ℝ => W * δ ^ p :=
        continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hp0.le)
      exact ContinuousAt.eventually_lt (f := fun δ => W * δ ^ p) hc.continuousAt
        continuousAt_const (by simp [Real.zero_rpow hp0.ne'])
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  have hε0 : (0 : ℝ) < ε := hε
  refine ⟨min (ε / 2) (r_c / 2), by positivity, (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro δ hδ hδ₀ g₁ g₂ Dg₁ Dg₂ hg₁ hg₂ hK hh hvan hM₂ hjet htt hint hstab
  obtain ⟨hc1, hc2, hδr, hδr₀, hc3⟩ := hεs ⟨hδ, by linarith [hδ₀.trans (min_le_left _ _)]⟩
  have hvan' : ∀ z, r_c ≤ ‖z‖ → g₂ z - g₁ z = 0 := fun z hz => sub_eq_zero.2 (hvan z hz)
  -- the sup of `g₂ - g₁` over the collar is attained
  have hcpt : IsCompact (Metric.closedBall (0 : E3) r_c ∩ {z | r_c - δ ≤ ‖z‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hne : (Metric.closedBall (0 : E3) r_c ∩ {z | r_c - δ ≤ ‖z‖}).Nonempty := by
    refine ⟨EuclideanSpace.single 0 r_c, ?_, ?_⟩
    · simp [abs_of_pos hr]
    · simp [abs_of_pos hr, hδ.le]
  obtain ⟨z₀, hz₀, hmax⟩ := hcpt.exists_isMaxOn hne
    (continuous_norm_of_contDiff hh).continuousOn
  set H := ‖g₂ z₀ - g₁ z₀‖ with hHdef
  have hH0 : 0 ≤ H := norm_nonneg (g₂ z₀ - g₁ z₀)
  have hz₀' : ‖z₀‖ ≤ r_c := by simpa using hz₀.1
  have hb : ∀ z, r_c - δ ≤ ‖z‖ → ‖g₂ z - g₁ z‖ ≤ H := by
    intro z hz
    rcases le_or_gt ‖z‖ r_c with h1 | h1
    · exact hmax ⟨by simpa using h1, hz⟩
    · exact form_norm_sub_le_of_eq (hvan z h1.le) hH0
  have hH1 : H ≤ 1 := ((collar_taylor_smallness_3D (h := fun z => g₂ z - g₁ z) hh hδr hvan' hM₂
    hz₀.2 hz₀').1).trans hc2.le
  have hHθ : H ≤ H ^ θ := by
    rcases hH0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hθ.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge h0 hH1 hθ1
  have hHθ0 : 0 ≤ H ^ θ := Real.rpow_nonneg hH0 _
  -- data bound on every collar ray
  have hdata : ∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
      |∫ t in (-τ)..τ, (g₂ (γ t) (γ' t) (γ' t) - g₁ (γ t) (γ' t) (γ' t))|
        ≤ Q * δ * (H ^ θ) ^ 2 * τ := by
    intro γ γ' γ'' τ hγ
    obtain ⟨η, η', η'', hη, hl, hrr⟩ := htt γ γ' γ'' τ hγ
    have hτ := hγ.hτ
    have h1 : τ < τ₀ := lt_of_pow_lt_pow_left₀ 2 hτ₀0.le
      ((collar_ray_duration hc₀ hC hM₁ hconv hδr hg₁ hγ).trans_lt hc1)
    have h2 : τ * (4 * (lipConst c₀ M₁ M K r_c + 1)) < 1 := by
      rwa [hτ₀, lt_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ τ * lipConst c₀ M₁ M K r_c := by positivity
    have h4 := collar_ray_remainder hr hδr hc₀ hC hM₁ hM hK0 hconv hg₁ hg₂ hK hh hγ hη hl hrr hH0
      (by positivity : 0 ≤ A * H ^ θ) hb (hint H hb) (by linarith) (by linarith)
    refine h4.trans ?_
    calc _ ≤ 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2 * P * δ * τ
          * ((1 + A) * H ^ θ) ^ 2 := by gcongr; linarith
      _ = _ := by rw [hQ]; ring
  have h1 := hstab _ (by positivity) hdata z₀ hz₀.2 hz₀'
  -- the order of vanishing pays for the loss
  have hHT : H ≤ T * δ ^ κ := hjet z₀ hz₀.2
  have h2 : (Q * δ * (H ^ θ) ^ 2) ^ α ≤ (Q * δ) ^ α * ((T * δ ^ κ) ^ e * H) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0, ← Real.rpow_mul hH0]
    rcases hH0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by push_cast; positivity)]; positivity
    · have h3 : H ^ (θ * ((2 : ℕ) : ℝ) * α) = H ^ e * H := by
        rw [← Real.rpow_add_one h0.ne']; congr 1; rw [he]; push_cast; ring
      rw [h3]
      gcongr
  have hWeq : K₀ * δ ^ (-m) * ((Q * δ) ^ α * (T * δ ^ κ) ^ e) = W * δ ^ p := by
    rw [Real.mul_rpow hQ0 hδ.le, Real.mul_rpow hT (by positivity), ← Real.rpow_mul hδ.le, hW, hp,
      show α + κ * e - m = -m + α + κ * e by ring, Real.rpow_add hδ, Real.rpow_add hδ]
    ring
  have hHzero : H = 0 := by
    have h3 : H ≤ W * δ ^ p * H := by
      calc H ≤ _ := h1
        _ ≤ K₀ * δ ^ (-m) * ((Q * δ) ^ α * ((T * δ ^ κ) ^ e * H)) := by gcongr
        _ = K₀ * δ ^ (-m) * ((Q * δ) ^ α * (T * δ ^ κ) ^ e) * H := by ring
        _ = _ := by rw [hWeq]
    have h4 := mul_le_mul_of_nonneg_right hc3.le hH0
    linarith
  intro z hz
  have h3 := hb z hz
  rw [hHzero] at h3
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

/-! ## The weakened hypothesis -/

/-- **The hypothesis with polynomial loss.** As `ScalarCollarHolderStability`, but the constant
in collars of depth `δ` is `K₀ δ^{-m}`: it may blow up as the collar gets thinner. The bound is
still up to the inner edge of the collar. -/
def ScalarCollarPolyStability (g₁ : Form3D) (Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R : ℝ) (k : ℕ) (α m : ℝ) (𝓠 : Set (E3 → ℝ)) : Prop :=
  ∀ r_c ∈ Ioc r₀ R, ∀ Λ : ℝ, ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ →
    ∀ q ∈ 𝓠, IsCollarFunction q r₀ r_c k Λ → ∀ B : ℝ, 0 ≤ B →
      (∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
        |∫ t in (-τ)..τ, q (γ t)| ≤ B * τ) →
      ∀ z, r_c - δ ≤ ‖z‖ → ‖z‖ ≤ r_c → |q z| ≤ K₀ * δ ^ (-m) * B ^ α

/-- The old hypothesis is the case `m = 0`, so the new one is weaker. -/
theorem scalarCollarPolyStability_of_holder {g₁ : Form3D} {Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R α : ℝ} {k : ℕ} {𝓠 : Set (E3 → ℝ)} (h : ScalarCollarHolderStability g₁ Dg₁ r₀ R k α 𝓠) :
    ScalarCollarPolyStability g₁ Dg₁ r₀ R k α 0 𝓠 := by
  intro r_c hr Λ
  obtain ⟨K₀, hK₀, δ₁, hδ₁, hst⟩ := h r_c hr Λ
  refine ⟨K₀, hK₀, δ₁, hδ₁, fun δ hδ hδ' q hq hN B hB hray z hz hz' => ?_⟩
  rw [neg_zero, Real.rpow_zero, mul_one]
  exact hst δ hδ hδ' q hq hN B hB hray z hz hz'

/-- A constant `K₀ δ^{-m}` with `m ≤ m'` and `δ ≤ 1` is at most `K₀ δ^{-m'}`: the hypothesis
gets weaker as `m` grows. -/
theorem scalarCollarPolyStability_mono {g₁ : Form3D} {Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R α m m' : ℝ} {k : ℕ} {𝓠 : Set (E3 → ℝ)} (hmm : m ≤ m')
    (h : ScalarCollarPolyStability g₁ Dg₁ r₀ R k α m 𝓠) :
    ScalarCollarPolyStability g₁ Dg₁ r₀ R k α m' 𝓠 := by
  intro r_c hr Λ
  obtain ⟨K₀, hK₀, δ₁, hδ₁, hst⟩ := h r_c hr Λ
  refine ⟨K₀, hK₀, min δ₁ 1, lt_min hδ₁ one_pos,
    fun δ hδ hδ' q hq hN B hB hray z hz hz' => ?_⟩
  refine (hst δ hδ (hδ'.trans (min_le_left _ _)) q hq hN B hB hray z hz hz').trans ?_
  have h1 : δ ^ (-m) ≤ δ ^ (-m') :=
    Real.rpow_le_rpow_of_exponent_ge hδ (hδ'.trans (min_le_right _ _)) (by linarith)
  have h2 : 0 ≤ B ^ α := Real.rpow_nonneg hB _
  gcongr

/-! ## One layer and rigidity -/

/-- **One layer, without a gauge, with polynomial loss.** For a general pair of metrics with the
same lens data that agree for `‖z‖ ≥ r`: if the linearised problem is Hölder stable for their
difference with constant `K₀ δ^{-m}`, `m < (2k - 1) α - k`, in all thin collars below `S_r`, then
they agree for `‖z‖ ≥ r - δ` for some `δ > 0`. -/
theorem exists_next_layer_of_polyStability {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α r K₀ δ₁ m : ℝ} {k : ℕ}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α) (hm : m < (2 * k - 1) * α - k)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hreg : ContDiff ℝ k fun z => g₂ z - g₁ z)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) (hr : r ∈ Ioc r₀ R)
    (hvan : ∀ z, r ≤ ‖z‖ → g₂ z = g₁ z) (hK₀ : 0 ≤ K₀) (hδ₁ : 0 < δ₁)
    (hst : ∀ δ, 0 < δ → δ ≤ δ₁ →
      LinearCollarStability g₁ g₂ Dg₁ r₀ r δ (K₀ * δ ^ (-m)) α) :
    ∃ δ > 0, ∀ z, r - δ ≤ ‖z‖ → g₂ z = g₁ z := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hreg2 : ContDiff ℝ 2 fun z => g₂ z - g₁ z := hreg.of_le (by exact_mod_cast hk)
  have hr0 : 0 < r := hr₀.trans hr.1
  have hvan0 : ∀ z, r ≤ ‖z‖ → g₂ z - g₁ z = 0 := fun z hz => sub_eq_zero.2 (hvan z hz)
  obtain ⟨Λ, M₂, hΛ, hM₂⟩ := exists_deriv_bounds hk hreg hvan0
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0)
  obtain ⟨A, hA, hint⟩ := collar_interpolation_order (k := k) (by omega) Λ
  have hconv' : 3 / (2 * c₀) * M * r < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr.2 (by positivity)) hconv
  have hθα : 1 ≤ 2 * (((k : ℝ) - 1) / k) * α := by
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hk0, one_mul]; exact hαk
  have hm' : m < α + (k : ℝ) * (2 * (((k : ℝ) - 1) / k) * α - 1) := by
    have h1 : α + (k : ℝ) * (2 * (((k : ℝ) - 1) / k) * α - 1) = (2 * k - 1) * α - k := by
      field_simp; ring
    rw [h1]; exact hm
  obtain ⟨δ₀, hδ₀, -, habs⟩ := nonlinear_collar_absorption_polyLoss_3D (M₂ := M₂) (A := A)
    (θ := ((k : ℝ) - 1) / k) (α := α) (K₀ := K₀) (m := m) (T := Λ) (κ := k) hr.1 hr0 hc₀ hC hM hM
    hK0 hconv' hA.le (div_pos hk1 hk0) (by rw [div_le_one hk0]; linarith) hα hθα hK₀ hΛ0 hm'
  obtain ⟨δ, hδ, h1, h2, h3⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ < r - r₀ := by
    have h := hr.1
    refine ⟨min (min δ₀ δ₁) ((r - r₀) / 2), lt_min (lt_min hδ₀ hδ₁) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans_lt (by linarith)⟩
  have htt := sameCollarTravelTimes_of_lens hr₀ hr.1 hr.2 hc₀ hC hM hK0 hconv hg₁ hg₂ hK₁ hK₂
    hreg2 hvan hlens h3
  have hjet : ∀ z, r - δ ≤ ‖z‖ → ‖g₂ z - g₁ z‖ ≤ Λ * δ ^ (k : ℝ) := by
    intro z hz
    rcases le_total ‖z‖ r with hz' | hz'
    · have h4 := norm_le_mul_pow_of_vanishing (h := fun z => g₂ z - g₁ z) hreg
        (by linarith : 0 < r - δ) hvan0 (fun w _ => hΛ w) z hz hz'
      refine h4.trans ?_
      rw [Real.rpow_natCast]
      gcongr
      linarith
    · exact form_norm_sub_le_of_eq (hvan z hz') (by positivity)
  exact ⟨δ, hδ, habs δ hδ h1 g₁ g₂ Dg₁ Dg₂ (collarBounds_mono hg₁ hr.2)
    (collarBounds_mono hg₂ hr.2) (derivLipschitz_mono hK₂ hr.2) hreg2 hvan (fun z _ => hM₂ z) hjet
    htt (fun H hH z hz => hint _ (fun z => g₂ z - g₁ z) (r - δ) r hreg hr0 hvan0 (fun z _ => hΛ z) H
      hH z hz) (hst δ hδ h2)⟩

/-- **One layer for a conformal pair, with polynomial loss.** -/
theorem exists_next_conformal_layer_polyLoss {f : E3 → ℝ} {g₁ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α m r : ℝ} {k : ℕ}
    {𝓠 : Set (E3 → ℝ)}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α) (hm : m < (2 * k - 1) * α - k)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g₁) (h𝓠 : conformalExcess f ∈ 𝓠)
    (hlens : SameShellLensData g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R)
    (hstab : ScalarCollarPolyStability g₁ Dg₁ r₀ R k α m 𝓠) (hr : r ∈ Ioc r₀ R)
    (hvan : ∀ z, r ≤ ‖z‖ → f z = 0) :
    ∃ δ > 0, ∀ z, r - δ ≤ ‖z‖ → f z = 0 := by
  have hq := contDiff_conformalExcess hf
  have hq0 : ∀ z, r ≤ ‖z‖ → conformalExcess f z = 0 := fun z hz =>
    conformalExcess_eq_zero_iff.2 (hvan z hz)
  obtain ⟨Λ, -, hΛ, -⟩ := exists_deriv_bounds hk hq hq0
  obtain ⟨K₀, hK₀, δ₁, hδ₁, hst⟩ := hstab r hr Λ
  have hrr : 0 < r - r₀ := sub_pos.2 hr.1
  obtain ⟨δ, hδ, h⟩ := exists_next_layer_of_polyStability (K₀ := C * K₀) (m := m)
    (δ₁ := min δ₁ (r - r₀)) hr₀ hc₀ hC hM hK0 hconv hk hα hαk hm hg₁ hg₂ hK₁ hK₂
    (contDiff_excess_smul hf hg) hlens hr
    (fun z hz => conformalChange_eq_of_eq_zero (hvan z hz) g₁) (by positivity) (lt_min hδ₁ hrr)
    fun δ hδ hδ' => by
      have h1 := linearCollarStability_of_scalar (K₀ := K₀ * δ ^ (-m)) (α := α) hc₀.le hC.le
        (hδ'.trans (min_le_right _ _)) (collarBounds_mono hg₁ hr.2) fun B hB hray =>
          hst δ hδ (hδ'.trans (min_le_left _ _)) _ h𝓠 ⟨hq, hq0, fun z _ => hΛ z⟩ B hB hray
      rwa [← mul_assoc] at h1
  refine ⟨min δ (r - r₀), lt_min hδ hrr, fun z hz => ?_⟩
  rcases le_total r ‖z‖ with h1 | h1
  · exact hvan z h1
  · exact eq_zero_of_conformalChange_eq hc₀ hg₁
      ⟨by linarith [min_le_right δ (r - r₀)], h1.trans hr.2⟩
      (h z (by linarith [min_le_left δ (r - r₀)]))

/-- Conformal rigidity with polynomial loss, for metrics given on the whole ball. -/
theorem conformal_outer_shell_rigidity_polyLoss_of_extension {f : E3 → ℝ} {g₁ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α m : ℝ} {k : ℕ}
    {𝓠 : Set (E3 → ℝ)}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α) (hm : m < (2 * k - 1) * α - k)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g₁) (hout : ∀ z, R ≤ ‖z‖ → f z = 0)
    (h𝓠 : conformalExcess f ∈ 𝓠)
    (hlens : SameShellLensData g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R)
    (hstab : ScalarCollarPolyStability g₁ Dg₁ r₀ R k α m 𝓠) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  refine outer_shell_vanishing_of_continuousOn_3D hr₀ hrR hf.continuous.continuousOn ?_
  intro r hr hprev x₀ hx₀
  have hvan : ∀ z, r ≤ ‖z‖ → f z = 0 := fun z hz =>
    eq_zero_of_vanishing_outside hf.continuous (hr₀.trans hr.1)
      (fun z hz => by
        rcases le_total ‖z‖ R with h1 | h1
        · exact hprev z ⟨(hr.1.trans hz).le, h1⟩ hz
        · exact hout z h1) hz
  obtain ⟨δ, hδ, hfin⟩ := exists_next_conformal_layer_polyLoss hr₀ hc₀ hC hM hK0 hconv hk hα hαk
    hm hg₁ hg₂ hK₁ hK₂ hf hg h𝓠 hlens hstab hr hvan
  refine ⟨δ, hδ, fun z hz => hfin z ?_⟩
  have h1 := norm_sub_norm_le x₀ z
  have h2 : ‖x₀‖ = r := by simpa using hx₀
  have h3 : ‖z - x₀‖ < δ := by simpa [dist_eq_norm] using hz.1
  rw [norm_sub_rev] at h1
  linarith

/-- **Conditional conformal rigidity of the outer shell with polynomial loss (BR-12c).** As
`conditional_conformal_outer_shell_rigidity_3D`, with the stability constant allowed to grow like
`K₀ δ^{-m}` in collars of depth `δ`, for any `m < (2k - 1) α - k`. With `m = 0` this is the old
theorem (`scalarCollarPolyStability_of_holder`).

The theorem is conditional: `hstab` with `𝓠 = Set.univ` is not proved in this library for any
metric, it is in the sup norm up to the inner edge of the collar, and it is stronger than the
weighted estimate of Uhlmann–Vasy, whose weight degenerates at that edge.

When `𝓠` contains small one-sign `C^k` bumps (as `Set.univ` and `signedFunctions` do), `hstab`
can only hold for `α ≤ k / (k + 1)` (argued on paper, not proved here). With `hαk` this leaves
no room for `k = 2`, and forces `α = 3/4` for `k = 3`; use `k ≥ 3`. -/
theorem conditional_conformal_outer_shell_rigidity_polyLoss_3D {g₁ g₂ : Form3D} {f : E3 → ℝ}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α m : ℝ} {k : ℕ}
    {𝓠 : Set (E3 → ℝ)}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α) (hm : m < (2 * k - 1) * α - k)
    (hext : HasConformalShellExtension g₁ g₂ f Dg₁ Dg₂ r₀ R c₀ C M K k)
    (h𝓠 : ∀ q : E3 → ℝ, (∀ z ∈ outerShell3D r₀ R, q z = Real.exp (2 * f z) - 1) → q ∈ 𝓠)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hstab : ScalarCollarPolyStability g₁ Dg₁ r₀ R k α m 𝓠) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 ∧ g₂ z = g₁ z := by
  obtain ⟨G, F, DG₁, DG₂, he, hG₁, hG₂, hL₁, hL₂, hF, hG, hout⟩ := hext
  have key := conformal_outer_shell_rigidity_polyLoss_of_extension (𝓠 := 𝓠) (α := α) (m := m) hr₀
    hrR hc₀ hC hM hK0 hconv hk hα hαk hm hG₁ hG₂ hL₁ hL₂ hF hG hout
    (h𝓠 _ fun z hz => by rw [conformalExcess, (he z hz).2.2.1])
    (fun γ γ' γ'' T hγ h1 h2 => by
      obtain ⟨η, η', η'', hη, h3⟩ := hlens γ γ' γ'' T (unitShellGeodesic_congr
        (fun z hz => ⟨(he z hz).1.symm, (he z hz).2.2.2.1.symm⟩) hγ) h1 h2
      exact ⟨η, η', η'', unitShellGeodesic_congr
        (fun z hz => ⟨(he z hz).2.1, (he z hz).2.2.2.2⟩) hη, h3⟩)
    (fun r_c hr Λ => by
      obtain ⟨K₀, hK₀, δ₁, hδ₁, hst⟩ := hstab r_c hr Λ
      refine ⟨K₀, hK₀, δ₁, hδ₁, fun δ hδ hδ' q hq hN B hB hray => hst δ hδ hδ' q hq hN B hB ?_⟩
      intro γ γ' γ'' τ hγ
      have he' : ∀ z ∈ outerShell3D r₀ r_c, G z = g₁ z ∧ DG₁ z = Dg₁ z := fun z hz =>
        have hz' : z ∈ outerShell3D r₀ R := ⟨hz.1, hz.2.trans hr.2⟩
        ⟨(he z hz').1, (he z hz').2.2.2.1⟩
      exact hray γ γ' γ'' τ ⟨unitShellGeodesic_congr he' hγ.toIsUnitShellGeodesic3D,
        hγ.in_collar, hγ.bdry_pos, hγ.bdry_neg⟩)
  intro z hz
  have h0 := key z hz
  refine ⟨(he z hz).2.2.1 ▸ h0, ?_⟩
  rw [← (he z hz).1, ← (he z hz).2.1, conformalChange_eq_of_eq_zero h0]

/-- The old hypotheses imply the new ones with `m = 0`: `k ≤ 2 (k - 1) α` gives
`0 < (2k - 1) α - k`. So `conditional_conformal_outer_shell_rigidity_polyLoss_3D` contains
`conditional_conformal_outer_shell_rigidity_3D`. -/
theorem polyLoss_order_of_holder {k : ℕ} {α : ℝ} (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α) : (0 : ℝ) < (2 * k - 1) * α - k := by
  nlinarith

/-- For the Euclidean metric and functions of one sign the weakened hypothesis holds for every
`m ≥ 0`, as a consequence of `euclid_scalarCollarHolderStability_signed`. This only shows that the
hypothesis can be met; it says nothing about functions that change sign. -/
theorem euclid_scalarCollarPolyStability_signed {r₀ R m : ℝ} (hr₀ : 0 < r₀) {k : ℕ} (hk : 1 ≤ k)
    (hm : 0 ≤ m) :
    ScalarCollarPolyStability euclid3D (fun _ _ _ => 0) r₀ R k ((k : ℝ) / (k + 1)) m
      (signedFunctions r₀ R) :=
  scalarCollarPolyStability_mono hm
    (scalarCollarPolyStability_of_holder (euclid_scalarCollarHolderStability_signed hr₀ hk))

end MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D
