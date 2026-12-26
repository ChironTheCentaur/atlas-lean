/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeClassR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobLink3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticRieszLp3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticEmbedLp3D

/-!
# The rate hypotheses for the pair `(P₁.clean, P₂′)`

The inputs of `habStep2Bound_rate_a2R` for the gauged pair `(P₁.clean, P₂′)`,
`P₂′ = habGaugeP P₁ P₂ S`, at `A`-support radius `4/5`, uniformly in the class pair and in `S`
(`habGaugeP_rate_bundle`): `MagCoeff`, the `L^{2r}` bound of `A`, `HabRateNorms s t'` at
`t' = min t s`, and the class facts of `habGaugeP_classR` / `HabMagClass.clean_facts`.

Tools: `slobNorm_le_of_le` (`W^{σ,3} ⊆ W^{τ,3}` for `0 < τ ≤ σ`, from the Gagliardo split
`slobD_le_interp` at scale `1`), `slobNorm_conj`, and `habRateNorms_of_le` (all twelve
`HabRateNorms` fields from `W^{s,3}` bounds of `A` and `W^{t,3}` bounds of the `q`-data).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Metric
open scoped ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D

/-- **`W^{σ,3}` is monotone in the order**: for `0 < τ ≤ σ`, `‖f‖_{W^{τ,3}} ≤ C ‖f‖_{W^{σ,3}}`. -/
theorem slobNorm_le_of_le {τ σ : ℝ} (hτ : 0 < τ) (hτσ : τ ≤ σ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, AEStronglyMeasurable f volume →
      slobNorm τ f ≤ C * slobNorm σ f := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞,
      K = 8 * ENNReal.ofReal (4 * Real.pi * ((1 : ℝ) ^ (-(3 * τ)) / (3 * τ))) := ⟨_, rfl⟩
  have hKt : K ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  refine ⟨1 + K ^ (1 / 3 : ℝ), ENNReal.add_ne_top.2 ⟨by simp,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKt⟩, fun f hf => ?_⟩
  have h1 := slobD_le_interp hτ hτσ one_pos hf
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul, ← hK] at h1
  obtain ⟨E, hE⟩ : ∃ E, E = eLpNorm f 3 volume := ⟨_, rfl⟩
  have hI : ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) = E ^ (3 : ℝ) := by
    rw [hE, eLpNorm_three_eq hf, ← ENNReal.rpow_mul]; norm_num
  rw [hI] at h1
  have h2 : slobD τ f ^ (1 / 3 : ℝ) ≤ slobD σ f ^ (1 / 3 : ℝ) + K ^ (1 / 3 : ℝ) * E := by
    calc slobD τ f ^ (1 / 3 : ℝ) ≤ (slobD σ f + K * E ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow h1 (by norm_num)
      _ ≤ slobD σ f ^ (1 / 3 : ℝ) + (K * E ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
  rw [slobNorm_eq, slobNorm_eq, ← hE]
  calc E + slobD τ f ^ (1 / 3 : ℝ) ≤ E + (slobD σ f ^ (1 / 3 : ℝ) + K ^ (1 / 3 : ℝ) * E) :=
        add_le_add le_rfl h2
    _ ≤ (1 + K ^ (1 / 3 : ℝ)) * (E + slobD σ f ^ (1 / 3 : ℝ)) := by
        rw [add_mul, one_mul, mul_add, ← add_assoc]
        gcongr
        exact le_self_add

theorem slobNorm_conj (σ : ℝ) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    slobNorm σ (fun x => conj (f x)) = slobNorm σ f := by
  unfold slobNorm
  congr 1
  · exact eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hf) hf
      (Eventually.of_forall fun x => Complex.norm_conj _)
  · congr 1
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    have hc : ‖conj (f x) - conj (f y)‖ₑ = ‖f x - f y‖ₑ := by
      rw [← map_sub, ← ofReal_norm, Complex.norm_conj, ofReal_norm]
    rw [hc]

theorem HabRateNorms.mono {s t Mc Mc' : ℝ} {P₁ P₂ : MagPot} (h : HabRateNorms s t Mc P₁ P₂)
    (hM : Mc ≤ Mc') : HabRateNorms s t Mc' P₁ P₂ := by
  have e := ENNReal.ofReal_le_ofReal hM
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨fun j => (h1 j).trans e, fun j => (h2 j).trans e, fun j => (h3 j).trans e,
    fun j => (h4 j).trans e, fun j => (h5 j).trans e, fun j => (h6 j).trans e,
    fun j => (h7 j).trans e, fun j => (h8 j).trans e, h9.trans e, h10.trans e, h11.trans e,
    fun j => (h12 j).trans e⟩

/-- **All twelve `HabRateNorms` fields** from `W^{s,3}` bounds `≤ B` of `A₁, A₂` and `W^{t,3}`
data bounds `≤ B` of `(g0, g)`, at any order `t' ∈ (0, min t s]`, with `Mc = C (B + B²)`. -/
theorem habRateNorms_of_le {s t t' : ℝ} (ht' : 0 < t') (hts : t' ≤ s) (htt : t' ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : ℝ} {P₁ P₂ : MagPot}, 0 ≤ B →
      (∀ j, Measurable (P₁.A j)) → (∀ j, Measurable (P₂.A j)) →
      AEStronglyMeasurable P₁.g0 volume → AEStronglyMeasurable P₂.g0 volume →
      (∀ j, AEStronglyMeasurable (P₁.g j) volume) →
      (∀ j, AEStronglyMeasurable (P₂.g j) volume) →
      (∀ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal B) →
      (∀ j, slobNorm s (fun x => (P₂.A j x : ℂ)) ≤ ENNReal.ofReal B) →
      dataNorm t P₁.g0 P₁.g ≤ ENNReal.ofReal B → dataNorm t P₂.g0 P₂.g ≤ ENNReal.ofReal B →
      HabRateNorms s t' (C * (B + B ^ 2)) P₁ P₂ := by
  obtain ⟨Cs, hCs, hms⟩ := slobNorm_le_of_le ht' hts
  obtain ⟨Ct, hCt, hmt⟩ := slobNorm_le_of_le ht' htt
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0∞,
      V = μB univ ^ (1 / (3 / 2 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal) := ⟨_, rfl⟩
  have hVt : V ≠ ⊤ := by
    rw [hV]
    refine ENNReal.rpow_ne_top_of_ne_zero ?_ ?_
    · simp only [μB, Measure.restrict_apply_univ]
      exact (measure_ball_pos volume (0 : R3) one_pos).ne'
    · simp only [μB, Measure.restrict_apply_univ]
      exact measure_ball_lt_top.ne
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0∞, Q = 1 + Cs + Ct + V := ⟨_, rfl⟩
  have hQt : Q ≠ ⊤ := by
    rw [hQ]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by simp, hCs⟩, hCt⟩,
      hVt⟩
  have h1Q : 1 ≤ Q := hQ ▸ le_add_right (le_add_right le_self_add)
  have hCsQ : Cs ≤ Q := hQ ▸ le_add_right (le_add_right le_add_self)
  have hCtQ : Ct ≤ Q := hQ ▸ le_add_right le_add_self
  have hVQ : V ≤ Q := hQ ▸ le_add_self
  refine ⟨40 * Q.toReal ^ 2, by positivity,
    fun {B P₁ P₂} hB hA₁m hA₂m hG₁ hG₂ hg₁ hg₂ hA₁ hA₂ hd₁ hd₂ => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ENNReal.ofReal B := ⟨_, rfl⟩
  rw [← hb] at hA₁ hA₂ hd₁ hd₂
  obtain ⟨W, hW⟩ : ∃ W, W = Q * (Q * (b + b ^ 2)) := ⟨_, rfl⟩
  have hMc : ENNReal.ofReal (40 * Q.toReal ^ 2 * (B + B ^ 2)) = 40 * W := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hQt,
      ENNReal.ofReal_add hB (by positivity), ENNReal.ofReal_pow hB, ← hb, hW]
    rw [show ENNReal.ofReal 40 = 40 by norm_num]
    ring
  rw [HabRateNorms, hMc]
  have key : ∀ {X : ℝ≥0∞} (n : ℝ≥0∞), n ≤ 40 → X ≤ n * W → X ≤ 40 * W :=
    fun n hn h => h.trans (by gcongr)
  have hb1 : b ≤ Q * (b + b ^ 2) :=
    calc b = 1 * b := (one_mul b).symm
      _ ≤ Q * (b + b ^ 2) := by gcongr; exact le_self_add
  have hc1 : ∀ {c}, c ≤ Q → c * b ≤ W := fun hc => hW ▸ mul_le_mul' hc hb1
  have hbW : b ≤ W := (one_mul b).symm.le.trans (hc1 h1Q)
  have hb2W : b * b ≤ W := by
    rw [hW, ← sq]
    calc b ^ 2 = 1 * (1 * b ^ 2) := by ring
      _ ≤ Q * (Q * (b + b ^ 2)) := by gcongr; exact le_add_self
  have h2W : ∀ {c}, c ≤ Q → c * (b + b) ≤ 2 * W := fun hc => by
    rw [mul_add, two_mul]; exact add_le_add (hc1 hc) (hc1 hc)
  have mA₁ : ∀ j, Measurable fun x => (P₁.A j x : ℂ) := fun j =>
    Complex.measurable_ofReal.comp (hA₁m j)
  have mA₂ : ∀ j, Measurable fun x => (P₂.A j x : ℂ) := fun j =>
    Complex.measurable_ofReal.comp (hA₂m j)
  have hdA : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≤ b + b := fun j =>
    (slobNorm_sub_le_ae (mA₁ j).aestronglyMeasurable (mA₂ j).aestronglyMeasurable s).trans
      (add_le_add (hA₁ j) (hA₂ j))
  have hgt₁ : ∀ j, slobNorm t (P₁.g j) ≤ b := fun j =>
    ((Finset.single_le_sum (f := fun i => slobNorm t (P₁.g i)) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans le_add_self).trans hd₁
  have hgt₂ : ∀ j, slobNorm t (P₂.g j) ≤ b := fun j =>
    ((Finset.single_le_sum (f := fun i => slobNorm t (P₂.g i)) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans le_add_self).trans hd₂
  have hg0₁ : slobNorm t P₁.g0 ≤ b := le_self_add.trans hd₁
  have hg0₂ : slobNorm t P₂.g0 ≤ b := le_self_add.trans hd₂
  have hdg : ∀ j, slobNorm t (fun x => P₁.g j x - P₂.g j x) ≤ b + b := fun j =>
    (slobNorm_sub_le_ae (hg₁ j) (hg₂ j) t).trans (add_le_add (hgt₁ j) (hgt₂ j))
  have hdata : ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, AEStronglyMeasurable g0 volume →
      (∀ j, AEStronglyMeasurable (g j) volume) → dataNorm t g0 g ≤ b →
      dataNorm t' g0 g ≤ 40 * W := fun {g0 g} h0 hg hd => key 1 (by norm_num) (by
    rw [one_mul]
    calc dataNorm t' g0 g ≤ Ct * slobNorm t g0 + ∑ j, Ct * slobNorm t (g j) := by
          unfold dataNorm
          gcongr with j
          · exact hmt _ h0
          · exact hmt _ (hg j)
      _ = Ct * dataNorm t g0 g := by rw [dataNorm, mul_add, Finset.mul_sum]
      _ ≤ Ct * b := by gcongr
      _ ≤ W := hc1 hCtQ)
  have hL3 : ∀ {f : R3 → ℂ} (σ : ℝ), eLpNorm f 3 μB ≤ slobNorm σ f := fun σ =>
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans le_self_add
  refine ⟨fun j => key 2 (by norm_num) ((hdA j).trans (by
      rw [two_mul]; exact add_le_add hbW hbW)),
    fun j => key 2 (by norm_num) ((hmt _ ((hg₁ j).sub (hg₂ j))).trans
      ((mul_le_mul' le_rfl (hdg j)).trans (h2W hCtQ))),
    fun j => key 1 (by norm_num) (by rw [one_mul]; exact (hA₁ j).trans hbW),
    fun j => key 1 (by norm_num) (by rw [one_mul]; exact (hA₂ j).trans hbW),
    fun j => key 1 (by norm_num) (by rw [one_mul, slobNorm_negA]; exact (hA₂ j).trans hbW),
    fun j => key 1 (by norm_num) (by
      rw [one_mul, slobNorm_conj t' (hg₁ j)]
      exact (hmt _ (hg₁ j)).trans ((mul_le_mul' le_rfl (hgt₁ j)).trans (hc1 hCtQ))),
    fun j => key 1 (by norm_num) (by
      rw [one_mul, slobNorm_conj t' (hg₂ j)]
      exact (hmt _ (hg₂ j)).trans ((mul_le_mul' le_rfl (hgt₂ j)).trans (hc1 hCtQ))),
    fun j => key 2 (by norm_num) ((hms (potDiff P₁ P₂ j)
      ((mA₁ j).aestronglyMeasurable.sub (mA₂ j).aestronglyMeasurable)).trans
      ((mul_le_mul' le_rfl (hdA j)).trans (h2W hCsQ))), ?_,
    hdata hG₁ hg₁ hd₁, hdata hG₂ hg₂ hd₂,
    fun j => key 2 (by norm_num) ((le_self_add.trans (hdA j)).trans (by
      rw [two_mul]; exact add_le_add hbW hbW))⟩
  -- the Step 0 data
  have e1 : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ) - P₂.A j x) 3 μB ≤ b + b := fun j =>
    (hL3 s).trans (hdA j)
  have hsq : ∀ (P : MagPot), (∀ j, Measurable fun x => (P.A j x : ℂ)) →
      (∀ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ b) →
      ∀ j, eLpNorm (fun x => (P.A j x : ℂ) ^ 2) (3 / 2) μB ≤ b * b := fun P hm hP j => by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 3) (q := 3) (r := 3 / 2)
      (μ := μB) (fun a c : ℂ => a * c) 1 continuous_mul (hm j).aestronglyMeasurable
      (hm j).aestronglyMeasurable (Eventually.of_forall fun x => by simp)
    simp only [ENNReal.coe_one, one_mul] at h
    rw [show (fun x => (P.A j x : ℂ) ^ 2) = fun x => (P.A j x : ℂ) * P.A j x by
      funext x; ring]
    exact h.trans (mul_le_mul' ((hL3 s).trans (hP j)) ((hL3 s).trans (hP j)))
  have e2 : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) (3 / 2) μB ≤
      b * b + b * b := fun j =>
    (eLpNorm_sub_le (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num)).trans
      (add_le_add (hsq P₁ mA₁ hA₁ j) (hsq P₂ mA₂ hA₂ j))
  have e3 : eLpNorm (fun x => P₁.g0 x - P₂.g0 x) (3 / 2) μB ≤ V * (b + b) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_three_of_le_three_halves le_rfl)
      (hG₁.sub hG₂).restrict).trans ?_
    rw [← hV, mul_comm]
    gcongr
    exact (hL3 t).trans ((slobNorm_sub_le_ae hG₁ hG₂ t).trans (add_le_add hg0₁ hg0₂))
  have e4 : ∀ j, eLpNorm (fun x => P₁.g j x - P₂.g j x) 3 μB ≤ b + b := fun j =>
    (hL3 t).trans (hdg j)
  refine key 32 (by norm_num) ?_
  unfold stepZeroHDat
  calc _ ≤ 2 * (∑ _j : Fin 3, (b + b)) + (∑ _j : Fin 3, (b * b + b * b)) + V * (b + b) +
        2 * (∑ _j : Fin 3, (b + b)) := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) e3) ?_
        · exact mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => e1 j)
        · exact Finset.sum_le_sum fun j _ => e2 j
        · exact mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => e4 j)
    _ ≤ 2 * (∑ _j : Fin 3, (W + W)) + (∑ _j : Fin 3, (W + W)) + 2 * W +
        2 * (∑ _j : Fin 3, (W + W)) := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) (h2W hVQ)) ?_
        · exact mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ => add_le_add hbW hbW)
        · exact Finset.sum_le_sum fun _ _ => add_le_add hb2W hb2W
        · exact mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ => add_le_add hbW hbW)
    _ = 32 * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

open MathlibExt.Analysis.Scattering.UnboundedMagneticEmbedLp3D in
/-- **The rate bundle for `(P₁.clean, P₂′)`**, `P₂′ = habGaugeP P₁ P₂ S`, at `A`-support radius
`4/5`: for class pairs (`0 < s < 1`, `0 < t`) with `MagCoeff` at `R₀ ≥ 4/5`, and `3 ≤ 2r < 3 + 3s`,
uniformly in the pair and in `S`, with `c = c(s)` and `K = K(s, t, r)`, `B = (1 + c) ε₀ + M`:
the class facts of both potentials, `MagCoeff`, unchanged `q`-data, `HabRateNorms s (min t s)`
and the `L^{2r}` bounds of `A`, all with `Mc = K (B + B²)`. -/
theorem habGaugeP_rate_bundle {s t r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t)
    (hr : 3 ≤ 2 * r) (hrs : 2 * r < 3 + 3 * s) :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 ≤ K ∧ ∀ {ε₀ M R₀ : ℝ} {P₁ P₂ : MagPot}, 0 ≤ ε₀ → 0 ≤ M →
      HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ → 4 / 5 ≤ R₀ →
      MagCoeff P₁ R₀ → MagCoeff P₂ R₀ → ∀ S : Finset ℤ,
      (HabMagClassR (4 / 5) (c * ε₀) s t M (habGaugeP P₁ P₂ S) ∧
        (∀ j, Measurable ((habGaugeP P₁ P₂ S).A j)) ∧
        (∀ j x, 4 / 5 < ‖x‖ → (habGaugeP P₁ P₂ S).A j x = 0) ∧
        ∑ j, slobNorm s (fun x => ((habGaugeP P₁ P₂ S).negA.A j x : ℂ)) ≤
          ENNReal.ofReal (c * ε₀) ∧
        MagCoeff (habGaugeP P₁ P₂ S) R₀ ∧
        (habGaugeP P₁ P₂ S).g0 = P₂.g0 ∧ (habGaugeP P₁ P₂ S).g = P₂.g) ∧
      (HabMagClassR (4 / 5) ε₀ s t M P₁.clean ∧ (∀ j, Measurable (P₁.clean.A j)) ∧
        (∀ j x, 4 / 5 < ‖x‖ → P₁.clean.A j x = 0) ∧
        ∑ j, slobNorm s (fun x => (P₁.clean.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
        ∑ j, slobNorm s (fun x => (P₁.clean.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
        MagCoeff P₁.clean R₀ ∧ P₁.clean.g0 = P₁.g0 ∧ P₁.clean.g = P₁.g) ∧
      HabRateNorms s (min t s) (K * ((1 + c) * ε₀ + M + ((1 + c) * ε₀ + M) ^ 2))
        P₁.clean (habGaugeP P₁ P₂ S) ∧
      (∀ j, eLpNorm (fun x => (P₁.clean.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
        ENNReal.ofReal (K * ((1 + c) * ε₀ + M + ((1 + c) * ε₀ + M) ^ 2))) ∧
      (∀ j, eLpNorm (fun x => ((habGaugeP P₁ P₂ S).A j x : ℂ)) (ENNReal.ofReal (2 * r))
        volume ≤ ENNReal.ofReal (K * ((1 + c) * ε₀ + M + ((1 + c) * ε₀ + M) ^ 2))) := by
  obtain ⟨c, hc, hcl⟩ := habGaugeP_classR hs0 hs1
  obtain ⟨C, hC, hR⟩ := habRateNorms_of_le (s := s) (t := t) (t' := min t s)
    (lt_min ht0 hs0) (min_le_right _ _) (min_le_left _ _)
  obtain ⟨Ce, hCe, hE⟩ := eLpNorm_le_slobNorm_of_lt hs0 hs1 hr hrs
  refine ⟨c, C + Ce.toReal, hc, by positivity,
    fun {ε₀ M R₀ P₁ P₂} hε hM h₁ h₂ hR₀ hP₁ hP₂ S => ?_⟩
  obtain ⟨h₂R, hm₂, hs₂, hn₂⟩ := hcl h₁ h₂ S
  obtain ⟨h₁R, hm₁, hs₁, hn₁, hg0, hg⟩ := h₁.clean_facts
  obtain ⟨B, hB⟩ : ∃ B, B = (1 + c) * ε₀ + M := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := hB ▸ by positivity
  have hεB : ENNReal.ofReal ε₀ ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (by rw [hB]; nlinarith)
  have hcB : ENNReal.ofReal (c * ε₀) ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (by rw [hB]; nlinarith)
  have hMB : ENNReal.ofReal M ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (by rw [hB]; nlinarith)
  have hsl₁ : ∀ j, slobNorm s (fun x => (P₁.clean.A j x : ℂ)) ≤ ENNReal.ofReal B := fun j =>
    ((Finset.single_le_sum (f := fun l => slobNorm s (fun x => (P₁.clean.A l x : ℂ)))
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans h₁R.2.2.1).trans hεB
  have hsl₂ : ∀ j, slobNorm s (fun x => ((habGaugeP P₁ P₂ S).A j x : ℂ)) ≤
      ENNReal.ofReal B := fun j =>
    ((Finset.single_le_sum
      (f := fun l => slobNorm s (fun x => ((habGaugeP P₁ P₂ S).A l x : ℂ)))
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans h₂R.2.2.1).trans hcB
  have hKB : C * (B + B ^ 2) ≤ (C + Ce.toReal) * (B + B ^ 2) := by
    have : 0 ≤ Ce.toReal * (B + B ^ 2) := by positivity
    nlinarith
  have hLp : ∀ {f : R3 → ℂ}, Measurable f → slobNorm s f ≤ ENNReal.ofReal B →
      eLpNorm f (ENNReal.ofReal (2 * r)) volume ≤
        ENNReal.ofReal ((C + Ce.toReal) * (B + B ^ 2)) := fun {f} hf hsf => by
    refine (hE f hf).trans ?_
    calc Ce * slobNorm s f ≤ Ce * ENNReal.ofReal B := by gcongr
      _ = ENNReal.ofReal (Ce.toReal * B) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCe]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have : 0 ≤ C * (B + B ^ 2) + Ce.toReal * B ^ 2 := by positivity
          nlinarith)
  refine ⟨⟨h₂R, hm₂, hs₂, hn₂, ⟨fun j => (h₂R.1 j).ofReal, hP₂.g3, hP₂.g0,
      fun j x hx => hs₂ j x (by linarith), hP₂.g00, hP₂.gj0⟩, rfl, rfl⟩,
    ⟨h₁R, hm₁, hs₁, h₁R.2.2.1, hn₁, ⟨fun j => (h₁R.1 j).ofReal, hP₁.g3, hP₁.g0,
      fun j x hx => hs₁ j x (by linarith), hP₁.g00, hP₁.gj0⟩, hg0, hg⟩, ?_,
    fun j => hLp (Complex.measurable_ofReal.comp (hm₁ j)) (hsl₁ j),
    fun j => hLp (Complex.measurable_ofReal.comp (hm₂ j)) (hsl₂ j)⟩
  refine HabRateNorms.mono (hR hB0 hm₁ hm₂ h₁R.2.2.2.1.aestronglyMeasurable
    h₂R.2.2.2.1.aestronglyMeasurable (fun j => (h₁R.2.2.2.2.1 j).aestronglyMeasurable)
    (fun j => (h₂R.2.2.2.2.1 j).aestronglyMeasurable) hsl₁ hsl₂
    (h₁R.2.2.2.2.2.2.2.1.trans hMB) (h₂R.2.2.2.2.2.2.2.1.trans hMB)) hKB

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
