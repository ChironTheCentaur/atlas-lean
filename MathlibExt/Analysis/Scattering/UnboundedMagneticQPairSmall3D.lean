/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticEmbedLp3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobInterp3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeCut3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQLeading3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobLink3D
public import MathlibExt.Analysis.Scattering.HabermanAvgPieceV3D

/-!
# q rate chain R3a: pair smallness from the `L²` size of the A-difference

`habPairSmall` (statement ms9/qsmall/PAIR_SMALL_STATEMENT.md, XuSX 11:47Z): for two potentials in
the class at radius `R` with `‖Hⱼ‖₂ ≤ ε ≤ 1`, `H = A₁ − A₂`, the Slobodeckij norms of `H` at
`s' = (1/3 + s)/2` and at `t`, the `L^r` norm of the `A²` datum, the `L³` norm of `H`, `magHDat`
and `∫_B |jDot U H|` are all `≤ D ε^{(positive power)}`, with `D` depending on `(ε₀, s, t, r)` only.

Routes, all elementary:
* `L³` from `L²` and `L⁴`: `∫|H|³ ≤ (∫|H|²)^{1/2} (∫|H|⁴)^{1/2}` (Cauchy–Schwarz), and
  `W^{s,3} ⊂ L⁴` because `4 < 3 + 3s` exactly when `s > 1/3` (`eLpNorm_le_slobNorm_of_lt`).
  In general `eLpNorm_interp`: `‖f‖_q ≤ ‖f‖₂^{a/q} ‖f‖_p^{(q−a)/q}`, `a = 2(p−q)/(p−2)`.
* Slobodeckij at `t' < s` (`slobNorm_small`): the Gagliardo split `slobD_le_interp` at scale
  `ρ = ε^{1/(3s)}`, so `D_{t'} ≲ ε^{(s−t')/s}`.
* `A²` datum: `a2Sq = ∑ Hⱼ (A₁ⱼ + A₂ⱼ)`, Cauchy–Schwarz in `L^r`, then `eLpNorm_interp` at
  `q = 2r < p₀ = (2r + 3 + 3s)/2 < 3 + 3s`.
* `jDot`: `|rotFrameZ| ≤ 2` and `L¹(B) ≤ |B|^{1/2} L²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPairSmall3D

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `∫⁻ ‖f‖ₑ^q ≤ (∫⁻ ‖f‖ₑ²)^{a/2} (∫⁻ ‖f‖ₑ^p)^{(q−a)/p}`, `a = 2(p−q)/(p−2)`, `2 < q < p`. -/
theorem lintegral_interp {q p : ℝ} (hq : 2 < q) (hqp : q < p) {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, ‖f x‖ₑ ^ q ≤ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (2 * (p - q) / (p - 2) / 2) *
      (∫⁻ x, ‖f x‖ₑ ^ p) ^ ((q - 2 * (p - q) / (p - 2)) / p) := by
  have hp2 : 0 < p - 2 := by linarith
  set a := 2 * (p - q) / (p - 2) with ha
  have ha0 : 0 < a := by rw [ha]; exact div_pos (by linarith) hp2
  have ha2 : a < 2 := by rw [ha, div_lt_iff₀ hp2]; linarith
  have hqa : q - a = p * (q - 2) / (p - 2) := by rw [ha]; field_simp; ring
  have hqa0 : 0 < q - a := by rw [hqa]; exact div_pos (mul_pos (by linarith) (by linarith)) hp2
  have hP : (2 / a).HolderConjugate (p / (q - a)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by rw [lt_div_iff₀ ha0]; linarith)]
    have hq2 : q - 2 ≠ 0 := by linarith
    have hp0 : p ≠ 0 := by linarith
    have hp2 : p - 2 ≠ 0 := by linarith
    have hq2' : -2 + q ≠ 0 := by linarith
    rw [hqa, ha]; field_simp; ring_nf; field_simp; ring
  have hm : AEMeasurable (fun x => ‖f x‖ₑ) volume := hf.aemeasurable.eNorm
  have hsplit : ∀ x, ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ a * ‖f x‖ₑ ^ (q - a) := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ ha0.le hqa0.le]; ring_nf
  simp_rw [hsplit]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hP (hm.pow_const a)
    (hm.pow_const (q - a))).trans_eq ?_
  simp_rw [← ENNReal.rpow_mul]
  have e1 : a * (2 / a) = 2 := by field_simp
  have e2 : (q - a) * (p / (q - a)) = p := by field_simp
  rw [e1, e2]
  congr 2 <;> field_simp

/-- **Lᵖ interpolation**: `‖f‖_q ≤ ‖f‖₂^{a/q} ‖f‖_p^{(q−a)/q}`, `a = 2(p−q)/(p−2)`, `2 < q < p`. -/
theorem eLpNorm_interp {q p : ℝ} (hq : 2 < q) (hqp : q < p) {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (ENNReal.ofReal q) volume ≤
      eLpNorm f 2 volume ^ (2 * (p - q) / (p - 2) / q) *
        eLpNorm f (ENNReal.ofReal p) volume ^ ((q - 2 * (p - q) / (p - 2)) / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le]
  simp only [ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow (lintegral_interp hq hqp hf) (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  simp_rw [← ENNReal.rpow_mul]
  congr 2 <;> ring

/-- **Slobodeckij smallness at `t' < s`** from `‖f‖₃ ≤ ε^{1/3} K₃` and `slobNorm s f ≤ K_s`:
`slobNorm t' f ≤ ε^{(1/3)(s−t')/s} (K₃ + (C (K_s³ + K₃³))^{1/3})`, `C = C(t', s)`. -/
theorem slobNorm_small {s t' : ℝ} (ht0 : 0 < t') (hts : t' < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ f : R3 → ℂ,
      AEStronglyMeasurable f volume → ∀ K₃ Ks : ℝ≥0∞,
      eLpNorm f 3 volume ≤ ENNReal.ofReal (ε ^ (1 / 3 : ℝ)) * K₃ → slobNorm s f ≤ Ks →
        slobNorm t' f ≤ ENNReal.ofReal (ε ^ (1 / 3 * ((s - t') / s))) *
          (K₃ + (C * (Ks ^ (3 : ℝ) + K₃ ^ (3 : ℝ))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC, hI⟩ := UnboundedMagneticSlobInterp3D.slobD_le_interp ht0 hts hs1
  refine ⟨C, hC, fun ε hε hε1 f hf K₃ Ks h3 hs => ?_⟩
  have hs0 : 0 < s := ht0.trans hts
  set e₁ := ε ^ ((s - t') / s) with he₁
  have hρ : 0 < ε ^ (1 / (3 * s)) := Real.rpow_pos_of_pos hε _
  have hD : slobD t' f ≤ _ := hI f hf _ hρ
  have hr1 : (ε ^ (1 / (3 * s))) ^ (3 * (s - t')) = e₁ := by
    rw [← Real.rpow_mul hε.le]; congr 1; field_simp
  have h3c : eLpNorm f 3 volume ^ (3 : ℝ) ≤ ENNReal.ofReal ε * K₃ ^ (3 : ℝ) := by
    calc eLpNorm f 3 volume ^ (3 : ℝ) ≤ (ENNReal.ofReal (ε ^ (1 / 3 : ℝ)) * K₃) ^ (3 : ℝ) :=
          ENNReal.rpow_le_rpow h3 (by norm_num)
      _ = ENNReal.ofReal ε * K₃ ^ (3 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hε.le]
          norm_num
  have hr2 : ENNReal.ofReal ((ε ^ (1 / (3 * s))) ^ (-(3 * t'))) * ENNReal.ofReal ε =
      ENNReal.ofReal e₁ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hε.le]
    conv_lhs => rw [show ε ^ (1 / (3 * s) * -(3 * t')) * ε =
      ε ^ (1 / (3 * s) * -(3 * t')) * ε ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hε, he₁]; congr 2; field_simp; ring
  have hDs : slobD s f ≤ Ks ^ (3 : ℝ) :=
    (slobD_le_slobNorm s f).trans (ENNReal.rpow_le_rpow hs (by norm_num))
  have hDt : slobD t' f ≤ ENNReal.ofReal e₁ * (C * (Ks ^ (3 : ℝ) + K₃ ^ (3 : ℝ))) := by
    refine hD.trans ?_
    rw [hr1]
    calc C * (ENNReal.ofReal e₁ * slobD s f +
          ENNReal.ofReal ((ε ^ (1 / (3 * s))) ^ (-(3 * t'))) * eLpNorm f 3 volume ^ (3 : ℝ))
        ≤ C * (ENNReal.ofReal e₁ * Ks ^ (3 : ℝ) +
          ENNReal.ofReal ((ε ^ (1 / (3 * s))) ^ (-(3 * t'))) *
            (ENNReal.ofReal ε * K₃ ^ (3 : ℝ))) := by gcongr
      _ = ENNReal.ofReal e₁ * (C * (Ks ^ (3 : ℝ) + K₃ ^ (3 : ℝ))) := by
          rw [← mul_assoc _ (ENNReal.ofReal ε), hr2]; ring
  have he : e₁ ^ (1 / 3 : ℝ) = ε ^ (1 / 3 * ((s - t') / s)) := by
    rw [he₁, ← Real.rpow_mul hε.le]; ring_nf
  have hle : ε ^ (1 / 3 : ℝ) ≤ ε ^ (1 / 3 * ((s - t') / s)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    have : (s - t') / s ≤ 1 := by rw [div_le_one hs0]; linarith
    nlinarith
  show eLpNorm f 3 volume + slobD t' f ^ (1 / 3 : ℝ) ≤ _
  rw [mul_add]
  gcongr
  · exact h3.trans (by gcongr)
  · calc slobD t' f ^ (1 / 3 : ℝ) ≤
          (ENNReal.ofReal e₁ * (C * (Ks ^ (3 : ℝ) + K₃ ^ (3 : ℝ)))) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow hDt (by norm_num)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), he]

/-- `‖f‖_q ≤ ε^α K^β` from `‖f‖₂ ≤ ε`, `‖f‖_p ≤ K` (`α, β` the interpolation exponents). -/
theorem eLpNorm_small {q p ε α β : ℝ} (hq : 2 < q) (hqp : q < p) (hε : 0 ≤ ε)
    (hα : 2 * (p - q) / (p - 2) / q = α) (hβ : (q - 2 * (p - q) / (p - 2)) / q = β)
    {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) {K : ℝ≥0∞}
    (h2 : eLpNorm f 2 volume ≤ ENNReal.ofReal ε)
    (hp : eLpNorm f (ENNReal.ofReal p) volume ≤ K) :
    eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (ε ^ α) * K ^ β := by
  have hp2 : 0 < p - 2 := by linarith
  have ha0 : 0 ≤ α := by
    rw [← hα]; exact div_nonneg (div_nonneg (by linarith) hp2.le) (by linarith)
  have hb0 : 0 ≤ β := by
    rw [← hβ]
    refine div_nonneg ?_ (by linarith)
    rw [sub_nonneg, div_le_iff₀ hp2]; nlinarith
  refine (eLpNorm_interp hq hqp hf).trans ?_
  rw [hα, hβ, ← ENNReal.ofReal_rpow_of_nonneg hε ha0]
  gcongr

/-- From `X ≤ ε^e · K` (`K ≠ ⊤`) to `X ≤ ofReal (D ε^e)` for any `D ≥ K.toReal`. -/
theorem le_ofReal_D {X K : ℝ≥0∞} {D y : ℝ} (hK : K ≠ ⊤) (hy : 0 ≤ y) (hD : K.toReal ≤ D)
    (h : X ≤ ENNReal.ofReal y * K) : X ≤ ENNReal.ofReal (D * y) := by
  refine h.trans ?_
  rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul hy, mul_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD hy)

theorem slobNorm_A_le {R ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClassR R ε₀ s t M P) (j : Fin 3) :
    slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ :=
  (Finset.single_le_sum (f := fun j => slobNorm s (fun x => (P.A j x : ℂ)))
    (fun _ _ => bot_le) (Finset.mem_univ j)).trans hP.2.2.1

theorem a2Sq_eq (P₁ P₂ : MagPot) :
    a2Sq P₁ P₂ = ∑ j, fun x => potDiff P₁ P₂ j x * ((P₁.A j x : ℂ) + P₂.A j x) := by
  funext x
  rw [Finset.sum_apply]
  unfold a2Sq potDiff
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **R3a: pair smallness from `‖H‖₂ ≤ ε`** (statement ms9/qsmall/PAIR_SMALL_STATEMENT.md). -/
theorem habPairSmall {R ε₀ s t M r : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hs : 1 / 3 < s)
    (hs1 : s < 1) (ht : 0 < t) (hts : t < s) (hr : 3 / 2 < r) (hr3 : r < 3) (h2r : 3 ≤ 2 * r)
    (h2r' : 2 * r < 3 + 3 * s) (hε₀ : 0 ≤ ε₀) (hM : 0 ≤ M) :
    ∃ D θ θ' u₁ u₂ : ℝ, 0 ≤ D ∧ 0 < θ ∧ 0 < θ' ∧ 0 < u₁ ∧ 0 < u₂ ∧
      ∀ P₁ P₂ : MagPot, HabMagClassR R ε₀ s t M P₁ → HabMagClassR R ε₀ s t M P₂ →
      (∀ j, Measurable (P₁.A j)) → (∀ j, Measurable (P₂.A j)) →
      (∀ j x, R < ‖x‖ → P₁.A j x = 0) → (∀ j x, R < ‖x‖ → P₂.A j x = 0) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ j, eLpNorm (potDiff P₁ P₂ j) 2 volume ≤ ENNReal.ofReal ε) →
        (∀ j, slobNorm ((1 / 3 + s) / 2) (potDiff P₁ P₂ j) ≤ ENNReal.ofReal (D * ε ^ (θ * u₂))) ∧
        eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (D * ε ^ θ') ∧
        (∀ j, slobNorm t (potDiff P₁ P₂ j) ≤ ENNReal.ofReal (D * ε ^ (θ * u₁))) ∧
        2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal (D * ε ^ θ) ∧
        magHDat P₁ P₂ ≤ ENNReal.ofReal (D * ε ^ θ) ∧
        (∀ U, ∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB ≤ D * ε) := by
  have _ := hR0; have _ := hR1; have _ := hM; have _ := hr3; have _ := hε₀
  have hs0 : 0 < s := by linarith
  set s' := (1 / 3 + s) / 2 with hs'
  have hs'0 : 0 < s' := by rw [hs']; linarith
  have hs's : s' < s := by rw [hs']; linarith
  set p₀ := (2 * r + (3 + 3 * s)) / 2 with hp₀
  -- constants
  obtain ⟨C4, hC4, hE4⟩ := UnboundedMagneticEmbedLp3D.eLpNorm_le_slobNorm_of_lt (s := s) (p := 4)
    hs0 hs1 (by norm_num) (by linarith)
  obtain ⟨Cp, hCp, hEp⟩ := UnboundedMagneticEmbedLp3D.eLpNorm_le_slobNorm_of_lt (s := s) (p := p₀)
    hs0 hs1 (by rw [hp₀]; linarith) (by rw [hp₀]; linarith)
  obtain ⟨Cr, hCr, hEr⟩ := UnboundedMagneticEmbedLp3D.eLpNorm_le_slobNorm_of_lt (s := s)
    (p := 2 * r) hs0 hs1 h2r h2r'
  obtain ⟨Ca, hCa, hSa⟩ := slobNorm_small hs'0 hs's hs1.le
  obtain ⟨Cc, hCc, hSc⟩ := slobNorm_small ht hts hs1.le
  set KA := ENNReal.ofReal ε₀ with hKA
  set KH := KA + KA with hKH
  set KS := (1 + 9 ^ (1 / 3 : ℝ)) * (KA + KA) with hKS
  set K4 := C4 * KH with hK4
  set K3 := K4 ^ (2 / 3 : ℝ) with hK3
  set θ' := 2 * (p₀ - 2 * r) / (p₀ - 2) / (2 * r) with hθ'
  set β' := (2 * r - 2 * (p₀ - 2 * r) / (p₀ - 2)) / (2 * r) with hβ'
  set Kp := (Cp * KH) ^ β' with hKp
  set Kb := 3 * (Kp * (Cr * KS)) with hKb
  set Ka := K3 + (Ca * (KH ^ (3 : ℝ) + K3 ^ (3 : ℝ))) ^ (1 / 3 : ℝ) with hKa
  set Kc := K3 + (Cc * (KH ^ (3 : ℝ) + K3 ^ (3 : ℝ))) ^ (1 / 3 : ℝ) with hKc
  set Kd := 2 * (3 * K3) with hKd
  set Km := 3 * (K3 * (2 + KS)) with hKm
  set V := μB Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hV
  set Ke := 3 * (2 * V) with hKe
  have hV' : V ≠ ⊤ := by
    have : μB Set.univ ≠ ⊤ := measure_ne_top _ _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this
  have hKA' : KA ≠ ⊤ := ENNReal.ofReal_ne_top
  have hKH' : KH ≠ ⊤ := by finiteness
  have hKS' : KS ≠ ⊤ := by finiteness
  have hK4' : K4 ≠ ⊤ := ENNReal.mul_ne_top hC4 hKH'
  have hK3' : K3 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK4'
  have hp₀2 : 0 < p₀ - 2 := by rw [hp₀]; linarith
  have hθ'0 : 0 < θ' := by
    rw [hθ']; exact div_pos (div_pos (by rw [hp₀]; linarith) hp₀2) (by linarith)
  have hβ'0 : 0 ≤ β' := by
    rw [hβ']; refine div_nonneg ?_ (by linarith)
    rw [sub_nonneg, div_le_iff₀ hp₀2]; rw [hp₀]; nlinarith
  have hKp' : Kp ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hβ'0 (ENNReal.mul_ne_top hCp hKH')
  have hKb' : Kb ≠ ⊤ := by
    have := ENNReal.mul_ne_top hCr hKS'
    finiteness
  have hKa' : Ka ≠ ⊤ := by
    have h1 : KH ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKH'
    have h2 : K3 ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK3'
    exact ENNReal.add_ne_top.2 ⟨hK3', ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top hCa (ENNReal.add_ne_top.2 ⟨h1, h2⟩))⟩
  have hKc' : Kc ≠ ⊤ := by
    have h1 : KH ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKH'
    have h2 : K3 ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK3'
    exact ENNReal.add_ne_top.2 ⟨hK3', ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top hCc (ENNReal.add_ne_top.2 ⟨h1, h2⟩))⟩
  have hKd' : Kd ≠ ⊤ := by finiteness
  have hKm' : Km ≠ ⊤ := by finiteness
  have hKe' : Ke ≠ ⊤ := by finiteness
  set D := Ka.toReal + Kb.toReal + Kc.toReal + Kd.toReal + Km.toReal + Ke.toReal with hD
  have t1 := Ka.toReal_nonneg; have t2 := Kb.toReal_nonneg; have t3 := Kc.toReal_nonneg
  have t4 := Kd.toReal_nonneg; have t5 := Km.toReal_nonneg; have t6 := Ke.toReal_nonneg
  refine ⟨D, 1 / 3, θ', (s - t) / s, (s - s') / s, by positivity, by norm_num, hθ'0,
    div_pos (by linarith) hs0, div_pos (by linarith) hs0, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hA₁ hA₂ _ _ ε hε hε1 hH2
  -- measurability
  have hm₁ : ∀ j, Measurable (fun x => (P₁.A j x : ℂ)) := fun j =>
    Complex.measurable_ofReal.comp (hA₁ j)
  have hm₂ : ∀ j, Measurable (fun x => (P₂.A j x : ℂ)) := fun j =>
    Complex.measurable_ofReal.comp (hA₂ j)
  have hmH : ∀ j, Measurable (potDiff P₁ P₂ j) := fun j => (hm₁ j).sub (hm₂ j)
  have hmS : ∀ j, Measurable (fun x => (P₁.A j x : ℂ) + P₂.A j x) := fun j =>
    (hm₁ j).add (hm₂ j)
  -- norms of H and S
  have hslH : ∀ j, slobNorm s (potDiff P₁ P₂ j) ≤ KH := fun j =>
    (UnboundedMagneticA1RateNoSq3D.slobNorm_sub_le (hm₁ j) (hm₂ j) s).trans
      (add_le_add (slobNorm_A_le hP₁ j) (slobNorm_A_le hP₂ j))
  have hslS : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) + P₂.A j x) ≤ KS := fun j =>
    (slobNorm_add_le (hm₁ j) (hm₂ j) s).trans
      (by rw [hKS]; gcongr <;> exact slobNorm_A_le ‹_› j)
  have h4 : ∀ j, eLpNorm (potDiff P₁ P₂ j) (ENNReal.ofReal 4) volume ≤ K4 := fun j =>
    (hE4 _ (hmH j)).trans (by rw [hK4]; gcongr; exact hslH j)
  have h3 : ∀ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal (ε ^ (1 / 3 : ℝ)) * K3 :=
    fun j => by
      have := eLpNorm_small (q := 3) (p := 4) (α := 1 / 3) (β := 2 / 3) (by norm_num)
        (by norm_num) hε.le (by norm_num) (by norm_num) (hmH j).aestronglyMeasurable (hH2 j)
        (h4 j)
      simpa only [ENNReal.ofReal_ofNat] using this
  -- (a), (c)
  have hA : ∀ j, slobNorm s' (potDiff P₁ P₂ j) ≤
      ENNReal.ofReal (D * ε ^ (1 / 3 * ((s - s') / s))) := fun j =>
    le_ofReal_D hKa' (by positivity) (by rw [hD]; linarith)
      (hSa ε hε hε1 _ (hmH j).aestronglyMeasurable K3 KH (h3 j) (hslH j))
  have hC : ∀ j, slobNorm t (potDiff P₁ P₂ j) ≤
      ENNReal.ofReal (D * ε ^ (1 / 3 * ((s - t) / s))) := fun j =>
    le_ofReal_D hKc' (by positivity) (by rw [hD]; linarith)
      (hSc ε hε hε1 _ (hmH j).aestronglyMeasurable K3 KH (h3 j) (hslH j))
  -- (b)
  have h2r0 : 0 < 2 * r := by linarith
  have hr0 : 0 < r := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 * r)) (ENNReal.ofReal (2 * r))
      (ENNReal.ofReal r) := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos h2r0, ← ENNReal.ofReal_inv_of_pos hr0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have hB : eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (D * ε ^ θ') := by
    refine le_ofReal_D hKb' (by positivity) (by rw [hD]; linarith) ?_
    rw [a2Sq_eq]
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (eLpNorm_sum_le hp1).trans ?_
    calc ∑ j, eLpNorm (fun x => potDiff P₁ P₂ j x * ((P₁.A j x : ℂ) + P₂.A j x))
          (ENNReal.ofReal r) volume
        ≤ ∑ _j : Fin 3, ENNReal.ofReal (ε ^ θ') * Kp * (Cr * KS) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hprod := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2 * r))
            (q := ENNReal.ofReal (2 * r)) (r := ENNReal.ofReal r) (μ := volume)
            (hmH j).aestronglyMeasurable (hmS j).aestronglyMeasurable
          refine hprod.trans ?_
          gcongr
          · exact eLpNorm_small (by linarith) (by rw [hp₀]; linarith) hε.le hθ'.symm hβ'.symm
              (hmH j).aestronglyMeasurable (hH2 j)
              ((hEp _ (hmH j)).trans (by gcongr; exact hslH j))
          · exact (hEr _ (hmS j)).trans (by gcongr; exact hslS j)
      _ = ENNReal.ofReal (ε ^ θ') * Kb := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKb]
          push_cast; ring
  -- (d)
  have hD3 : 2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤
      ENNReal.ofReal (D * ε ^ (1 / 3 : ℝ)) := by
    refine le_ofReal_D hKd' (by positivity) (by rw [hD]; linarith) ?_
    calc 2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume
        ≤ 2 * ∑ _j : Fin 3, ENNReal.ofReal (ε ^ (1 / 3 : ℝ)) * K3 := by
          gcongr with j; exact h3 j
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKd]
          push_cast; ring
  -- magHDat
  have hMg : magHDat P₁ P₂ ≤ ENNReal.ofReal (D * ε ^ (1 / 3 : ℝ)) := by
    refine le_ofReal_D hKm' (by positivity) (by rw [hD]; linarith) ?_
    calc magHDat P₁ P₂ ≤ ∑ _j : Fin 3, ENNReal.ofReal (ε ^ (1 / 3 : ℝ)) * K3 * (2 + KS) := by
          refine Finset.sum_le_sum fun j _ => ?_
          gcongr
          · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h3 j)
          · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
              ((HabermanAvgPieceV3D.eLpNorm_le_slobNorm s _).trans (hslS j))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKm]
          push_cast; ring
  -- (e)
  have hE : ∀ U, ∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB ≤ D * ε := by
    intro U
    have hmJ : Measurable (jDot U (potDiff P₁ P₂)) := by
      unfold jDot
      exact Finset.measurable_sum _ fun j _ => measurable_const.mul (hmH j)
    rw [integral_norm_eq_lintegral_eNorm hmJ.aestronglyMeasurable]
    have hL : ∫⁻ x, ‖jDot U (potDiff P₁ P₂) x‖ₑ ∂μB ≤ ENNReal.ofReal ε * Ke := by
      calc ∫⁻ x, ‖jDot U (potDiff P₁ P₂) x‖ₑ ∂μB
          ≤ ∫⁻ x, ∑ j, 2 * ‖potDiff P₁ P₂ j x‖ₑ ∂μB := by
            refine lintegral_mono fun x => ?_
            unfold jDot
            refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [eNorm_mul]
            gcongr
            have := UnboundedMagneticQLeading3D.norm_rotFrameZ_le U j
            rw [← ofReal_norm]
            calc ENNReal.ofReal ‖rotFrameZ U j‖ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal this
              _ = 2 := by norm_num
        _ = ∑ j, 2 * ∫⁻ x, ‖potDiff P₁ P₂ j x‖ₑ ∂μB := by
            rw [lintegral_finsetSum' _ fun j _ => ((hmH j).eNorm.const_mul _).aemeasurable]
            exact Finset.sum_congr rfl fun j _ => lintegral_const_mul' _ _ (by norm_num)
        _ ≤ ∑ _j : Fin 3, 2 * (ENNReal.ofReal ε * V) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj : ∫⁻ x, ‖potDiff P₁ P₂ j x‖ₑ ∂μB ≤ ENNReal.ofReal ε * V := by
              rw [← eLpNorm_one_eq_lintegral_eNorm]
              swap; · exact (hmH j).aestronglyMeasurable
              calc eLpNorm (potDiff P₁ P₂ j) 1 μB ≤ eLpNorm (potDiff P₁ P₂ j) 2 μB *
                    μB Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
                    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
                      (hmH j).aestronglyMeasurable
                _ ≤ ENNReal.ofReal ε * V := by
                    rw [hV]; gcongr
                    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hH2 j)
            gcongr
        _ = ENNReal.ofReal ε * Ke := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKe]
            push_cast; ring
    have hL' := le_ofReal_D hKe' hε.le (le_refl _) hL
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hL').trans ?_
    gcongr
    rw [hD]; linarith
  refine ⟨hA, hB, hC, hD3, hMg, hE⟩

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPairSmall3D
