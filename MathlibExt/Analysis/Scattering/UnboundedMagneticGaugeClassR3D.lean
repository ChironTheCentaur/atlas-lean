/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeExport3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D

/-!
# The gauged potential `P₂′` lies in the class at radius `4/5`

For a pair `P₁, P₂` in Haberman's class `HabMagClass ε₀ s t M` and any finite set of scales `S`,
the gauged potential `P₂′ = habGaugeP P₁ P₂ S` of MS8 (`habGauge_spec`) lies in the class at
`A`-support radius `4/5`, `HabMagClassR (4/5) (c ε₀) s t M`, with `c = c(s)` independent of the
pair and of `S` (`habGaugeP_classR`). The fields:

* `A₂′ = A₂ + ∇ψ ∈ L³` and `= 0` off `closedBall 0 (4/5)` (pointwise);
* `Σⱼ ‖A₂′ⱼ‖_{W^{s,3}} ≤ c ε₀` by the gauge Sobolev rung `exists_slobNorm_habGauge_A_le`;
* the `q`-data are unchanged by the gauge (and by `clean`), so their fields and `qDist` carry over
  (`4/5 > 1/2`);
* uniqueness of the Dirichlet problem transfers through `u ↦ e^{iψ} u` (`isMagSolB_gauge`).

`P₁.clean` meets the same facts at radius `1/2 ≤ 4/5` (`clean_classR`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Gauge transfer of solutions and of uniqueness -/

/-- A solution for `P` gauges to a solution for `P.gauge ψ`: `u ↦ e^{-iψ} u`. -/
theorem isMagSolB_gauge {P : MagPot} {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (h : IsMagSolB P u G) :
    IsMagSolB (P.gauge ψ) (fun x => gaugeE ψ x * u x)
      (fun j x => gaugeE ψ x * G j x + pd j (gaugeE ψ) x * u x) := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have he := contDiff_gaugeE hψ
  obtain ⟨C, hCe, -, hCde, -⟩ := exists_bound_gaugeE hψ hψc
  refine ⟨h.1.mul he hCe hCde, fun w Gw hw => ?_⟩
  simp only [magForm, magIntegrand_gauge P hψd]
  exact h.2 _ _ (hw.mul he hCe hCde)

theorem pdR_neg (j : Fin 3) {ψ : R3 → ℝ} (x : R3) : pdR j (fun y => -ψ y) x = -pdR j ψ x := by
  simp [pdR]

/-- Gauging back by `-ψ` returns the potential. -/
theorem MagPot.gauge_gauge_neg (P : MagPot) (ψ : R3 → ℝ) :
    (P.gauge ψ).gauge (fun y => -ψ y) = P := by
  cases P
  simp only [MagPot.gauge, MagPot.mk.injEq, and_true]
  funext j x
  rw [pdR_neg]; ring

theorem gaugeE_mul_gaugeE_neg (ψ : R3 → ℝ) (x : R3) :
    gaugeE ψ x * gaugeE (fun y => -ψ y) x = 1 := by
  simp only [gaugeE, ← Complex.exp_add]
  push_cast; ring_nf; exact Complex.exp_zero

/-- **Uniqueness transfers through the gauge.** -/
theorem uniq_gauge {P : MagPot} {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hP : ∀ u Gu, IsH10B u Gu → IsMagSolB P u Gu → u =ᵐ[volume] 0) :
    ∀ u Gu, IsH10B u Gu → IsMagSolB (P.gauge ψ) u Gu → u =ᵐ[volume] 0 := by
  intro u Gu hu hsol
  have hψ' : ContDiff ℝ ∞ (fun y => -ψ y) := hψ.neg
  have hψc' : HasCompactSupport (fun y => -ψ y) := hψc.neg
  have h1 := isMagSolB_gauge hψ' hψc' hsol
  rw [MagPot.gauge_gauge_neg] at h1
  obtain ⟨C, hCe, -, hCde, -⟩ := exists_bound_gaugeE hψ' hψc'
  have h0 := hP _ _ (hu.mul (contDiff_gaugeE hψ') hCe hCde) h1
  filter_upwards [h0] with x hx
  have e : u x = gaugeE ψ x * (gaugeE (fun y => -ψ y) x * u x) := by
    rw [← mul_assoc, gaugeE_mul_gaugeE_neg, one_mul]
  simp only [Pi.zero_apply] at hx ⊢
  rw [e, hx, mul_zero]

/-! ## `P.clean` and the gauged potential -/

section Class

variable {ε₀ s t M : ℝ} {P P₁ P₂ : MagPot}

theorem HabMagClass.uniq_clean (h : HabMagClass ε₀ s t M P) :
    ∀ u Gu, IsH10B u Gu → IsMagSolB P.clean u Gu → u =ᵐ[volume] 0 := by
  intro u Gu hu hsol
  refine h.2.2.2.2.2.2.2.2.2 u Gu hu ⟨hsol.1, fun w Gw hw => ?_⟩
  rw [← h.magForm_clean]
  exact hsol.2 w Gw hw

theorem HabMagClass.clean_g0 (P : MagPot) : P.clean.g0 = P.g0 := rfl

theorem HabMagClass.clean_g (P : MagPot) : P.clean.g = P.g := rfl

/-- `P.clean` is in the class at radius `1/2` (its own class), with pointwise support. -/
theorem HabMagClass.clean_classR (h : HabMagClass ε₀ s t M P) :
    HabMagClassR (1 / 2) ε₀ s t M P.clean := by
  refine ⟨fun j => h.memLp_clean le_rfl j, fun j => Eventually.of_forall fun x hx =>
    h.clean_eq_zero j (by simpa [mem_closedBall_zero_iff, not_le] using hx), ?_, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.uniq_clean⟩
  simp only [h.slobNorm_clean]
  exact h.2.2.1

theorem HabMagClassR.mono {R R' ε₀ ε₀' s t M : ℝ} {P : MagPot}
    (h : HabMagClassR R ε₀ s t M P) (hR : R ≤ R') (hε : ε₀ ≤ ε₀') :
    HabMagClassR R' ε₀' s t M P :=
  ⟨h.1, fun j => (h.2.1 j).mono fun _x hx hxR =>
    hx fun hm => hxR (closedBall_subset_closedBall hR hm),
    h.2.2.1.trans (ENNReal.ofReal_le_ofReal hε), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    fun φ hφ hd => h.2.2.2.2.2.2.2.2.1 φ hφ (hd.mono_right (closedBall_subset_closedBall hR)),
    h.2.2.2.2.2.2.2.2.2⟩


theorem slobNorm_negA (σ : ℝ) (P : MagPot) (j : Fin 3) :
    slobNorm σ (fun x => (P.negA.A j x : ℂ)) = slobNorm σ (fun x => (P.A j x : ℂ)) := by
  simp only [MagPot.negA, Complex.ofReal_neg]
  exact slobNorm_neg σ _

theorem continuous_pdR {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (j : Fin 3) : Continuous (pdR j ψ) :=
  (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem memLp_pdR {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (j : Fin 3)
    (p : ℝ≥0∞) : MemLp (pdR j ψ) p volume :=
  (continuous_pdR hψ j).memLp_of_hasCompactSupport (hψc.fderiv_apply (𝕜 := ℝ) _)

theorem habGaugeP_eq (P₁ P₂ : MagPot) (S : Finset ℤ) :
    habGaugeP P₁ P₂ S = P₂.clean.gauge (habGaugeR S (habDiff P₁ P₂)) := rfl

/-- **`P₂′` is in the class at radius `4/5`**, with `ε₀' = c ε₀`, `c = c(s)` uniform in the pair
and in `S`; the `q`-modulus `M` is unchanged. Also: `A₂′` measurable, `= 0` pointwise off
`closedBall 0 (4/5)`, and the `W^{s,3}` smallness of `−A₂′`. -/
theorem habGaugeP_classR {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {ε₀ t M : ℝ} {P₁ P₂ : MagPot}, HabMagClass ε₀ s t M P₁ →
      HabMagClass ε₀ s t M P₂ → ∀ S : Finset ℤ,
        HabMagClassR (4 / 5) (c * ε₀) s t M (habGaugeP P₁ P₂ S) ∧
        (∀ j, Measurable ((habGaugeP P₁ P₂ S).A j)) ∧
        (∀ j x, 4 / 5 < ‖x‖ → (habGaugeP P₁ P₂ S).A j x = 0) ∧
        ∑ j, slobNorm s (fun x => ((habGaugeP P₁ P₂ S).negA.A j x : ℂ)) ≤
          ENNReal.ofReal (c * ε₀) := by
  obtain ⟨C, hC, hg⟩ := exists_slobNorm_habGauge_A_le hs0 hs1 (1 / 2)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, K = 3 * ((1 + 9 ^ (1 / 3 : ℝ)) * (1 + C * 6)) := ⟨_, rfl⟩
  have hKt : K ≠ ⊤ := by
    rw [hK]
    refine ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ?_ ?_)
    · exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)⟩
    · exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top hC (by simp)⟩
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun {ε₀ t M P₁ P₂} h₁ h₂ S => ?_⟩
  obtain ⟨H, hH⟩ : ∃ H, H = habDiff P₁ P₂ := ⟨_, rfl⟩
  have hHi : ∀ l, Integrable (H l) := fun l =>
    hH ▸ (h₁.integrable_clean l).sub (h₂.integrable_clean l)
  have hHm : ∀ l, Measurable (H l) := fun l =>
    hH ▸ (h₁.measurable_clean l).sub (h₂.measurable_clean l)
  have hHs : ∀ l x, 1 / 2 < ‖x‖ → H l x = 0 := fun l x hx => by
    simp only [hH, habDiff, h₁.clean_eq_zero l hx, h₂.clean_eq_zero l hx, sub_zero]
  have hψ := contDiff_habGaugeR S hHi
  have hψc := hasCompactSupport_habGaugeR S H
  obtain ⟨E, hE⟩ : ∃ E, E = ENNReal.ofReal ε₀ := ⟨_, rfl⟩
  have hA₁ : ∀ l, slobNorm s (fun x => (P₁.A l x : ℂ)) ≤ E := fun l => hE ▸
    (Finset.single_le_sum (f := fun l => slobNorm s (fun x => (P₁.A l x : ℂ)))
      (fun _ _ => zero_le) (Finset.mem_univ l)).trans h₁.2.2.1
  have hA₂ : ∀ l, slobNorm s (fun x => (P₂.A l x : ℂ)) ≤ E := fun l => hE ▸
    (Finset.single_le_sum (f := fun l => slobNorm s (fun x => (P₂.A l x : ℂ)))
      (fun _ _ => zero_le) (Finset.mem_univ l)).trans h₂.2.2.1
  have hHl : ∀ l, slobNorm s (habC H l) ≤ 2 * E := fun l => by
    have e : habC H l = fun x => (P₁.clean.A l x : ℂ) - (P₂.clean.A l x : ℂ) := by
      funext x; simp [habC, hH, habDiff]
    rw [e]
    refine (slobNorm_sub_le_ae
      (Complex.measurable_ofReal.comp (h₁.measurable_clean l)).aestronglyMeasurable
      (Complex.measurable_ofReal.comp (h₂.measurable_clean l)).aestronglyMeasurable s).trans ?_
    simp only [Function.comp_def]
    rw [h₁.slobNorm_clean, h₂.slobNorm_clean, two_mul]
    exact add_le_add (hA₁ l) (hA₂ l)
  have hj : ∀ j, slobNorm s (fun x => ((habGaugeP P₁ P₂ S).A j x : ℂ)) ≤
      (1 + 9 ^ (1 / 3 : ℝ)) * (1 + C * 6) * E := fun j => by
    have := hg P₂.clean S H (fun l => h₂.measurable_clean l) hHi hHm hHs j
    rw [hH] at this
    refine this.trans ?_
    rw [h₂.slobNorm_clean, mul_assoc]
    gcongr
    calc slobNorm s (fun x => (P₂.A j x : ℂ)) + C * ∑ l, slobNorm s (habC (habDiff P₁ P₂) l)
        ≤ E + C * ∑ _l : Fin 3, 2 * E := by
          gcongr with l
          · exact hA₂ j
          · exact hH ▸ hHl l
      _ = (1 + C * 6) * E := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsum : ∑ j, slobNorm s (fun x => ((habGaugeP P₁ P₂ S).A j x : ℂ)) ≤
      ENNReal.ofReal (K.toReal * ε₀) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKt, ← hE]
    calc ∑ j, slobNorm s (fun x => ((habGaugeP P₁ P₂ S).A j x : ℂ))
        ≤ ∑ _j : Fin 3, (1 + 9 ^ (1 / 3 : ℝ)) * (1 + C * 6) * E := Finset.sum_le_sum fun j _ => hj j
      _ = K * E := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
          push_cast; ring
  have hsupp : ∀ j x, 4 / 5 < ‖x‖ → (habGaugeP P₁ P₂ S).A j x = 0 := fun j x hx =>
    habGauge_A_eq_zero P₂.clean S (habDiff P₁ P₂) (by norm_num)
      (fun l y hy => h₂.clean_eq_zero l hy) j hx
  have hmeas : ∀ j, Measurable ((habGaugeP P₁ P₂ S).A j) := fun j =>
    (h₂.measurable_clean j).add (hH ▸ continuous_pdR hψ j).measurable
  refine ⟨⟨fun j => (h₂.memLp_clean le_rfl j).add (hH ▸ memLp_pdR hψ hψc j 3),
    fun j => Eventually.of_forall fun x hx =>
      hsupp j x (by simpa [mem_closedBall_zero_iff, not_le] using hx),
    hsum, h₂.2.2.2.1, h₂.2.2.2.2.1, h₂.2.2.2.2.2.1, h₂.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2.1,
    fun φ hφ hd => h₂.2.2.2.2.2.2.2.2.1 φ hφ
      (hd.mono_right (closedBall_subset_closedBall (by norm_num))), ?_⟩, hmeas, hsupp, ?_⟩
  · rw [habGaugeP_eq, ← hH]
    exact uniq_gauge hψ hψc h₂.uniq_clean
  · simp only [slobNorm_negA]
    exact hsum

/-- **`P₁.clean` meets the same facts at radius `4/5`**: in the class, measurable, `= 0` pointwise
off `closedBall 0 (4/5)`, the `W^{s,3}` smallness of `−A₁`; its `q`-data are those of `P₁`. -/
theorem HabMagClass.clean_facts (h : HabMagClass ε₀ s t M P) :
    HabMagClassR (4 / 5) ε₀ s t M P.clean ∧ (∀ j, Measurable (P.clean.A j)) ∧
      (∀ j x, 4 / 5 < ‖x‖ → P.clean.A j x = 0) ∧
      ∑ j, slobNorm s (fun x => (P.clean.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
      P.clean.g0 = P.g0 ∧ P.clean.g = P.g := by
  refine ⟨HabMagClassR.mono h.clean_classR (by norm_num) le_rfl, h.measurable_clean,
    fun j x hx => h.clean_eq_zero j (by linarith), ?_, rfl, rfl⟩
  simp only [slobNorm_negA, h.slobNorm_clean]
  exact h.2.2.1

end Class

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
