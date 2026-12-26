/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D

/-!
# A small bump potential (Theorem A example, step D1)

`exPot λ = (A, g₀, g)` with `A = (0, 0, λφ)`, `g₀ = λφ`, `g = 0`, for a fixed smooth bump `φ`
supported in `ball 0 (1/4)`. Facts: the fractional norms of a bounded Lipschitz function with
bounded support are finite, the norms scale linearly in `λ`, so for small `λ` the potential lies in
Haberman's class `HabMagClass ε₀ s t M`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### The fractional norm of a bounded Lipschitz function with bounded support -/

/-- **Gagliardo bound**: `gagl t ψ ≤ 2 |closedBall 0 R| ∫ multK`. -/
theorem gagl_le_of_far {t M L R : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {ψ : R3 → ℂ}
    (hψb : ∀ x, ‖ψ x‖ ≤ M) (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖)
    (hψ0 : ∀ x, x ∉ closedBall (0 : R3) R → ψ x = 0) :
    gagl t ψ ≤ 2 * volume (closedBall (0 : R3) R) * ∫⁻ z, multK t M L z := by
  set K := closedBall (0 : R3) R
  have hK : MeasurableSet K := measurableSet_closedBall
  have hmK := measurable_multK t M L
  have hpt : ∀ x y, ‖ψ x - ψ y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) ≤
      K.indicator 1 x * multK t M L (x - y) + K.indicator 1 y * multK t M L (x - y) := by
    intro x y
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Pi.one_apply, one_mul]
      exact (multK_bound hM hL hψb hψL x y).trans le_self_add
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, Pi.one_apply, one_mul]
      exact (multK_bound hM hL hψb hψL x y).trans le_add_self
    rw [hψ0 x hx, hψ0 y hy, sub_self, enorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.zero_div]
    exact zero_le'
  have hm1 : ∀ x, Measurable fun y => K.indicator 1 x * multK t M L (x - y) := fun x =>
    (hmK.comp (measurable_const.sub measurable_id)).const_mul _
  have hm2 : ∀ x, Measurable fun y => K.indicator 1 y * multK t M L (x - y) := fun x =>
    (measurable_one.indicator hK).mul (hmK.comp (measurable_const.sub measurable_id))
  have hfin : ∀ x, K.indicator (1 : R3 → ℝ≥0∞) x ≠ ⊤ := fun x => by
    by_cases hx : x ∈ K <;> simp [hx]
  unfold gagl
  calc _ ≤ ∫⁻ x, ∫⁻ y, (K.indicator 1 x * multK t M L (x - y) +
        K.indicator 1 y * multK t M L (x - y)) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∫⁻ x, (K.indicator 1 x * (∫⁻ z, multK t M L z) +
        ∫⁻ y, K.indicator 1 y * multK t M L (x - y)) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_add_left (hm1 x), lintegral_const_mul' _ _ (hfin x),
          lintegral_sub_left_eq_self (multK t M L) x]
    _ = (∫⁻ x, K.indicator 1 x * (∫⁻ z, multK t M L z)) +
        ∫⁻ x, ∫⁻ y, K.indicator 1 y * multK t M L (x - y) :=
        lintegral_add_left ((measurable_one.indicator hK).mul_const _) _
    _ = volume K * (∫⁻ z, multK t M L z) + volume K * (∫⁻ z, multK t M L z) := by
        have h1 : ∫⁻ x, K.indicator 1 x * (∫⁻ z, multK t M L z) =
            volume K * (∫⁻ z, multK t M L z) := by
          rw [lintegral_mul_const _ (measurable_one.indicator hK), lintegral_indicator_one hK]
        have h2 : ∫⁻ x, ∫⁻ y, K.indicator 1 y * multK t M L (x - y) =
            volume K * (∫⁻ z, multK t M L z) := by
          rw [lintegral_lintegral_swap ((((measurable_one.indicator hK).comp measurable_snd).mul
            (hmK.comp (measurable_fst.sub measurable_snd))).aemeasurable)]
          calc ∫⁻ y, ∫⁻ x, K.indicator 1 y * multK t M L (x - y)
              = ∫⁻ y, K.indicator 1 y * (∫⁻ z, multK t M L z) := by
                refine lintegral_congr fun y => ?_
                rw [lintegral_const_mul' _ _ (hfin y), lintegral_sub_right_eq_self]
            _ = _ := h1
        rw [h1, h2]
    _ = _ := by rw [two_mul, add_mul]

theorem gagl_ne_top_of_far {t M L R : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {ψ : R3 → ℂ} (hψb : ∀ x, ‖ψ x‖ ≤ M) (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖)
    (hψ0 : ∀ x, x ∉ closedBall (0 : R3) R → ψ x = 0) : gagl t ψ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
    measure_closedBall_lt_top.ne) (lintegral_multK_ne_top ht0 ht1 M L))
    (gagl_le_of_far hM hL hψb hψL hψ0)

/-- `gagl t (c ψ) = ‖c‖ₑ³ gagl t ψ`. -/
theorem gagl_const_mul (t : ℝ) (c : ℂ) (ψ : R3 → ℂ) :
    gagl t (fun x => c * ψ x) = ‖c‖ₑ ^ (3 : ℝ) * gagl t ψ := by
  unfold gagl
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
  refine lintegral_congr fun y => ?_
  rw [← mul_sub, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_div_assoc]

/-- `slobNorm t (c ψ) = ‖c‖ₑ slobNorm t ψ`. -/
theorem slobNorm_const_mul' (t : ℝ) (c : ℂ) (ψ : R3 → ℂ) :
    slobNorm t (fun x => c * ψ x) = ‖c‖ₑ * slobNorm t ψ := by
  rw [slobNorm_eq_gagl, slobNorm_eq_gagl, gagl_const_mul,
    show (fun x => c * ψ x) = c • ψ from rfl, eLpNorm_const_smul,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, mul_add]
  norm_num

theorem slobNorm_ne_top_of_far {t M L R : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 ≤ M)
    (hL : 0 ≤ L) {ψ : R3 → ℂ} (hψc : Continuous ψ) (hψb : ∀ x, ‖ψ x‖ ≤ M)
    (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖)
    (hψ0 : ∀ x, x ∉ closedBall (0 : R3) R → ψ x = 0) : slobNorm t ψ ≠ ⊤ := by
  have hc : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => hψ0 x hx
  rw [slobNorm_eq_gagl]
  exact ENNReal.add_ne_top.2 ⟨(hψc.memLp_of_hasCompactSupport hc).eLpNorm_ne_top,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (gagl_ne_top_of_far ht0 ht1 hM hL hψb hψL hψ0)⟩

/-! ### The bump -/

/-- The bump: `1` on `closedBall 0 (1/8)`, support `ball 0 (1/4)`. -/
def exBump : ContDiffBump (0 : R3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- `φ` as a complex function. -/
def exPhi (x : R3) : ℂ := ((exBump x : ℝ) : ℂ)

theorem exBump_far {x : R3} (hx : 1 / 4 ≤ ‖x‖) : exBump x = 0 :=
  exBump.zero_of_le_dist (by simpa [exBump, dist_zero_right] using hx)

theorem exPhi_far {x : R3} (hx : 1 / 4 ≤ ‖x‖) : exPhi x = 0 := by
  simp [exPhi, exBump_far hx]

theorem exBump_off {x : R3} {R : ℝ} (hR : 1 / 4 ≤ R) (hx : x ∉ closedBall (0 : R3) R) :
    exBump x = 0 :=
  exBump_far (hR.trans (by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hx)).le))

theorem exPhi_off {x : R3} {R : ℝ} (hR : 1 / 4 ≤ R) (hx : x ∉ closedBall (0 : R3) R) :
    exPhi x = 0 := by
  simp [exPhi, exBump_off hR hx]

theorem norm_exPhi_le (x : R3) : ‖exPhi x‖ ≤ 1 := by
  rw [exPhi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg exBump.nonneg]
  exact exBump.le_one

theorem contDiff_exPhi {n : ℕ∞} : ContDiff ℝ n exPhi :=
  Complex.ofRealCLM.contDiff.comp (exBump.contDiff (n := n))

theorem continuous_exPhi : Continuous exPhi := contDiff_exPhi (n := 0).continuous

theorem hasCompactSupport_exPhi : HasCompactSupport exPhi :=
  exBump.hasCompactSupport.comp_left Complex.ofReal_zero

theorem exists_lip_exPhi : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖exPhi x - exPhi y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := (contDiff_exPhi (n := 1)).lipschitzWith_of_hasCompactSupport
    hasCompactSupport_exPhi (by norm_num)
  exact ⟨C, C.2, fun x y => by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hC.dist_le_mul x y⟩

/-- The Lipschitz constant of `φ`. -/
def exL : ℝ := exists_lip_exPhi.choose

theorem exL_nonneg : 0 ≤ exL := exists_lip_exPhi.choose_spec.1

theorem exPhi_lip (x y : R3) : ‖exPhi x - exPhi y‖ ≤ exL * ‖x - y‖ :=
  exists_lip_exPhi.choose_spec.2 x y

theorem slobNorm_exPhi_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : slobNorm t exPhi ≠ ⊤ :=
  slobNorm_ne_top_of_far ht0 ht1 zero_le_one exL_nonneg continuous_exPhi norm_exPhi_le exPhi_lip
    (R := 1 / 4) fun x hx => exPhi_off le_rfl hx

/-- The fractional norm of `φ`, as a real number. -/
def exS (t : ℝ) : ℝ := (slobNorm t exPhi).toReal

theorem exS_nonneg (t : ℝ) : 0 ≤ exS t := ENNReal.toReal_nonneg

theorem slobNorm_smul_exPhi {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {lam : ℝ} (hl : 0 ≤ lam) :
    slobNorm t (fun x => (lam : ℂ) * exPhi x) = ENNReal.ofReal (lam * exS t) := by
  rw [slobNorm_const_mul', ENNReal.ofReal_mul hl, exS, ENNReal.ofReal_toReal
    (slobNorm_exPhi_ne_top ht0 ht1), ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hl]

/-! ### The potential -/

/-- **The example potential** `A = (0, 0, λφ)`, `g₀ = λφ`, `g = 0`. -/
def exPot (lam : ℝ) : MagPot :=
  ⟨fun j x => if j = 2 then lam * exBump x else 0, fun x => (lam : ℂ) * exPhi x, fun _ _ => 0⟩

theorem exPot_A_two (lam : ℝ) (x : R3) : (exPot lam).A 2 x = lam * exBump x := rfl

theorem exPot_A_ne {lam : ℝ} {j : Fin 3} (hj : j ≠ 2) (x : R3) : (exPot lam).A j x = 0 := by
  simp [exPot, hj]

theorem exPot_A_cpx (lam : ℝ) (j : Fin 3) :
    (fun x => ((exPot lam).A j x : ℂ)) =
      if j = 2 then (fun x => (lam : ℂ) * exPhi x) else fun _ => 0 := by
  by_cases hj : j = 2
  · subst hj; funext x; simp [exPot, exPhi]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hj)]; funext x; simp [exPot_A_ne hj]

theorem isSmallPot_exPot {lam : ℝ} (hl : 0 ≤ lam) : IsSmallPot lam (exPot lam) := by
  have hb : ∀ x, |lam * exBump x| ≤ lam := fun x => by
    rw [abs_mul, abs_of_nonneg hl, abs_of_nonneg exBump.nonneg]
    exact mul_le_of_le_one_right hl exBump.le_one
  refine ⟨fun j => ?_, ?_, fun j => measurable_const, fun j x => ?_, fun x => ?_, fun j x => ?_⟩
  · by_cases hj : j = 2
    · subst hj; exact measurable_const.mul exBump.continuous.measurable
    · simp only [exPot, hj, ite_false]; exact measurable_const
  · exact measurable_const.mul continuous_exPhi.measurable
  · by_cases hj : j = 2
    · subst hj; exact hb x
    · rw [exPot_A_ne hj, abs_zero]; exact hl
  · have := hb x
    change ‖(lam : ℂ) * exPhi x‖ ≤ lam
    rw [exPhi, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact this
  · simp [exPot, hl]

/-! ### Uniqueness for small potentials -/

/-- `b(U, U)` is the real part of `Q(u, conj u)` when `U` represents `(u, Gu)`. -/
theorem bForm_self_eq {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P) (U : hSpace)
    {u : R3 → ℂ} {Gu : Fin 3 → R3 → ℂ}
    (h0 : (fun x => cptL 0 ((U : VS) x)) =ᵐ[volume] u)
    (hj : ∀ j, (fun x => cptL j.succ ((U : VS) x)) =ᵐ[volume] Gu j) :
    bForm ha hP U U =
      (magForm P u Gu (fun x => conj (u x)) (fun j x => conj (Gu j x))).re := by
  rw [bForm_apply, magForm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h0, ae_restrict_of_ae (ae_all_iff.2 hj)] with x hx0 hxj
  refine magIntegrand_congr_pt hx0 hxj ?_ fun j => ?_
  · change conj (cptL 0 ((U : VS) x)) = conj (u x); rw [hx0]
  · change conj (cptL j.succ ((U : VS) x)) = conj (Gu j x); rw [hxj j]

/-- **Uniqueness for small potentials**: an `H¹₀(B)` solution vanishes. -/
theorem eq_zero_of_isMagSolB_small {P : MagPot} {a KP : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    (hKP : 0 ≤ KP) (hPo : ∀ U : hSpace, ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2)
    (hsmall : a * (1 + 7 * KP) ≤ 1 / 4) {u : R3 → ℂ} {Gu : Fin 3 → R3 → ℂ}
    (h0 : IsH10B u Gu) (hs : IsMagSolB P u Gu) : u =ᵐ[volume] 0 := by
  obtain ⟨U, hU0, hUj⟩ := exists_hSpace_of_isH10B h0
  have hb : bForm ha hP U U = 0 := by
    rw [bForm_self_eq ha hP U hU0 hUj, hs.2 _ _ (IsH10B.conj h0), Complex.zero_re]
  have hc := bForm_coercive ha hP hKP hPo hsmall U
  rw [hb, mul_zero] at hc
  have hU : U = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (le_antisymm hc (sq_nonneg _)))
  have hz : (fun x => cptL 0 ((U : VS) x)) =ᵐ[volume] 0 := by
    rw [hU]
    filter_upwards [Lp.coeFn_zero EV 2 (volume : Measure R3)] with x hx
    rw [Submodule.coe_zero, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  exact hU0.symm.trans hz

/-! ### Class membership -/

theorem memLp_exPot_A {lam : ℝ} (j : Fin 3) : MemLp ((exPot lam).A j) 3 volume := by
  by_cases hj : j = 2
  · subst hj
    exact (continuous_const.mul exBump.continuous).memLp_of_hasCompactSupport
      (exBump.hasCompactSupport.mul_left)
  · have : (exPot lam).A j = 0 := funext (exPot_A_ne hj)
    rw [this]; exact MemLp.zero

theorem memLp_exPot_g0 {lam : ℝ} {p : ℝ≥0∞} : MemLp (exPot lam).g0 p volume :=
  (continuous_const.mul continuous_exPhi).memLp_of_hasCompactSupport
    hasCompactSupport_exPhi.mul_left

theorem sum_slobNorm_exPot_A {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 ≤ lam) :
    ∑ j, slobNorm s (fun x => ((exPot lam).A j x : ℂ)) = ENNReal.ofReal (lam * exS s) := by
  rw [Fin.sum_univ_three, exPot_A_cpx, exPot_A_cpx, exPot_A_cpx, if_neg (by decide),
    if_neg (by decide), if_pos rfl, slobNorm_zero, zero_add, zero_add,
    slobNorm_smul_exPhi hs0 hs1 hl]

theorem qDist_exPot_off (lam : ℝ) {φ : R3 → ℂ}
    (hd : Disjoint (tsupport φ) (closedBall (0 : R3) (1 / 2))) : qDist (exPot lam) φ = 0 := by
  have hpt : ∀ x, (exPot lam).g0 x * φ x = 0 := fun x => by
    by_cases hx : ‖x‖ < 1 / 4
    · have hxB : x ∈ closedBall (0 : R3) (1 / 2) := by
        rw [mem_closedBall_zero_iff]; linarith
      rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.1 hd hxB), mul_zero]
    · change (lam : ℂ) * exPhi x * φ x = 0
      rw [exPhi_far (not_lt.1 hx), mul_zero, zero_mul]
  unfold qDist
  rw [show (fun x => (exPot lam).g0 x * φ x) = fun _ => 0 from funext hpt]
  simp [exPot]

/-- **The example potential is in Haberman's class for small `λ`.** -/
theorem exists_habMagClass_exPot {ε₀ s t M : ℝ} (hε : 0 < ε₀) (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 < M) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam, 0 ≤ lam → lam ≤ lam₀ → HabMagClass ε₀ s t M (exPot lam) := by
  obtain ⟨KP, hKP, hPo⟩ := exists_poincare_sq
  set c₁ := ε₀ / (exS s + 1)
  set c₂ := M / (exS t + 1)
  set c₃ := 1 / (4 * (1 + 7 * KP))
  have hS1 := exS_nonneg s
  have hS2 := exS_nonneg t
  refine ⟨min (min c₁ c₂) c₃, lt_min (lt_min (by positivity) (by positivity)) (by positivity),
    fun lam hl hle => ?_⟩
  have h1 : lam ≤ c₁ := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 : lam ≤ c₂ := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h3 : lam ≤ c₃ := hle.trans (min_le_right _ _)
  have hlS : ∀ {S c : ℝ}, 0 ≤ S → 0 < c → lam ≤ c / (S + 1) → lam * S ≤ c := fun {S c} hS hc h => by
    rw [le_div_iff₀ (by linarith)] at h; nlinarith
  have hsm : lam * (1 + 7 * KP) ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  refine ⟨memLp_exPot_A, fun j => Eventually.of_forall fun x hx => ?_, ?_, memLp_exPot_g0,
    fun j => MemLp.zero, Eventually.of_forall fun x hx => ?_,
    fun j => Eventually.of_forall fun x _ => rfl, ?_, fun φ _ hd => qDist_exPot_off lam hd,
    fun u Gu h0 hsol => eq_zero_of_isMagSolB_small hl (isSmallPot_exPot hl) hKP hPo hsm h0 hsol⟩
  · by_cases hj : j = 2
    · subst hj; rw [exPot_A_two, exBump_off (by norm_num) hx, mul_zero]
    · exact exPot_A_ne hj x
  · rw [sum_slobNorm_exPot_A hs0 hs1 hl]
    exact ENNReal.ofReal_le_ofReal (hlS hS1 hε h1)
  · change (lam : ℂ) * exPhi x = 0; rw [exPhi_off (by norm_num) hx, mul_zero]
  · have hg : ∀ j, slobNorm t ((exPot lam).g j) = 0 := fun j => slobNorm_zero t
    simp only [hg, Finset.sum_const_zero, add_zero]
    rw [show (exPot lam).g0 = fun x => (lam : ℂ) * exPhi x from rfl, slobNorm_smul_exPhi ht0 ht1 hl]
    exact ENNReal.ofReal_le_ofReal (hlS hS2 hM h2)

end MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D
