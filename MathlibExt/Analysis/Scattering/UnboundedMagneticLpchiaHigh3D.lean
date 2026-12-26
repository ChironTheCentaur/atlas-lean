/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaSupport3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaLine3D

/-!
# Case (III) of the `a ∇A` term of Lemma lpchia: high plane frequencies against a small box

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md` (III), freeze `a2/D4_HIGH_FREEZE.md`. This file is
one step of Lemma lpchia (arXiv 1512.01580), not the theorem.

`lintegral_box_highmul_le`: for `μ, l ≤ κ/8`,
`∫_{box(μ,l)} |𝓕(P_κ f · h)|² ≤ C (μ l / κ²) · sup_b ‖∂̄f‖²_{L²(slice b)} · ∫_{shell κ} |𝓕 h|²`.

1. On the box only the plane frequencies of `h` in the shell `κ/16 ≤ max|ξ₁,₂|`, `|ξ₁,₂| ≤ 6κ`
   matter: `𝓕(P_κ f · h) = 𝓕(P_κ f · W h)` there, where `W` has plane symbol `1` on
   `box(μ,l) − supp 𝓕(P_κ f)` (`fourier_mul_eq_integral`).
2. Box Bernstein (`lintegral_box_le_L1`) and Cauchy–Schwarz on each plane, with the slice
   ellipticity `sliceP_lpK_le` for `P_κ f`.
3. Plancherel for `W h`: its symbol is bounded by `1` and supported in the shell.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open scoped ENNReal ContDiff

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- plane-frequency shell `κ/16 ≤ max(|ξ₁|,|ξ₂|)`, `|ξ₁|, |ξ₂| ≤ 6κ`. -/
def shellS (κ : ℝ) : Set R3 :=
  {ξ | (κ / 16 ≤ |inner ℝ (ev 0) ξ| ∨ κ / 16 ≤ |inner ℝ (ev 1) ξ|) ∧
    |inner ℝ (ev 0) ξ| ≤ 6 * κ ∧ |inner ℝ (ev 1) ξ| ≤ 6 * κ}

theorem measurableSet_shellS (κ : ℝ) : MeasurableSet (shellS κ) := by
  have h0 : Measurable fun ξ : R3 => |inner ℝ (ev 0) ξ| :=
    (continuous_abs.comp (continuous_const.inner continuous_id)).measurable
  have h1 : Measurable fun ξ : R3 => |inner ℝ (ev 1) ξ| :=
    (continuous_abs.comp (continuous_const.inner continuous_id)).measurable
  exact ((measurableSet_le measurable_const h0).union (measurableSet_le measurable_const h1)).inter
    ((measurableSet_le h0 measurable_const).inter (measurableSet_le h1 measurable_const))

/-! ## Plane symbols of box kernels -/

/-- the box symbol `φ(ξ₁/a) φ(ξ₂/a)`. -/
def symP (a : ℝ) (ξ : R3) : ℝ := phiB (inner ℝ (ev 0) ξ / a) * phiB (inner ℝ (ev 1) ξ / a)

theorem symP_nonneg (a : ℝ) (ξ : R3) : 0 ≤ symP a ξ := mul_nonneg (phiB_nonneg _) (phiB_nonneg _)

theorem symP_le_one (a : ℝ) (ξ : R3) : symP a ξ ≤ 1 := by
  unfold symP
  nlinarith [phiB_nonneg (inner ℝ (ev 0) ξ / a), phiB_nonneg (inner ℝ (ev 1) ξ / a),
    phiB_le_one (inner ℝ (ev 0) ξ / a), phiB_le_one (inner ℝ (ev 1) ξ / a)]

theorem symP_eq_one {a : ℝ} (ha : 0 < a) {ξ : R3} (h0 : |inner ℝ (ev 0) ξ| ≤ a)
    (h1 : |inner ℝ (ev 1) ξ| ≤ a) : symP a ξ = 1 := by
  rw [symP, phiB_div_eq_one ha h0, phiB_div_eq_one ha h1, one_mul]

theorem symP_eq_zero {a : ℝ} (ha : 0 < a) {ξ : R3}
    (h : 2 * a ≤ |inner ℝ (ev 0) ξ| ∨ 2 * a ≤ |inner ℝ (ev 1) ξ|) : symP a ξ = 0 := by
  rcases h with h | h
  · rw [symP, phiB_div_eq_zero ha h, zero_mul]
  · rw [symP, phiB_div_eq_zero ha h, mul_zero]

theorem abs_symP_sub_le (a b : ℝ) (ξ : R3) : |symP a ξ - symP b ξ| ≤ 1 := by
  rw [abs_le]; constructor <;>
    linarith [symP_nonneg a ξ, symP_nonneg b ξ, symP_le_one a ξ, symP_le_one b ξ]

theorem continuous_symP {a : ℝ} : Continuous (symP a) := by
  unfold symP
  exact (contDiff_phiB.continuous.comp (by fun_prop)).mul
    (contDiff_phiB.continuous.comp (by fun_prop))

/-- the symbol integral `∫ e(−⟨pl y, ξ⟩) K(y) dy`. -/
def sym3 (K : ℝ × ℝ → ℂ) (ξ : R3) : ℂ := ∫ y, (𝐞 (-inner ℝ (pl y) ξ) : ℂ) * K y

theorem sym3_scaleK_kB {a : ℝ} (ha : 0 < a) (ξ : R3) :
    sym3 (scaleK a a kB kB) ξ = (symP a ξ : ℂ) := by
  unfold sym3
  simp_rw [inner_pl, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, scaleK]
  have : ∀ y : ℝ × ℝ, (𝐞 (-(y.1 * inner ℝ (ev 0) ξ)) : ℂ) * (𝐞 (-(y.2 * inner ℝ (ev 1) ξ)) : ℂ) *
      ((a : ℂ) * kB (a * y.1) * ((a : ℂ) * kB (a * y.2))) =
      ((𝐞 (-(y.1 * inner ℝ (ev 0) ξ)) : ℂ) * ((a : ℂ) * kB (a * y.1))) *
      ((𝐞 (-(y.2 * inner ℝ (ev 1) ξ)) : ℂ) * ((a : ℂ) * kB (a * y.2))) := fun y => by ring
  simp_rw [this]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (fun s => (𝐞 (-(s * inner ℝ (ev 0) ξ)) : ℂ) * ((a : ℂ) * kB (a * s)))
      (fun t => (𝐞 (-(t * inner ℝ (ev 1) ξ)) : ℂ) * ((a : ℂ) * kB (a * t))),
    integral_fourierChar_scale ha, integral_fourierChar_scale ha, fourier_kB, fourier_kB, symP]
  push_cast; ring

theorem sym3_sub {K L : ℝ × ℝ → ℂ} (hK : Integrable K) (hL : Integrable L) (ξ : R3) :
    sym3 (K - L) ξ = sym3 K ξ - sym3 L ξ := by
  unfold sym3
  simp_rw [Pi.sub_apply, mul_sub]
  have hc : AEStronglyMeasurable (fun y : ℝ × ℝ => (𝐞 (-inner ℝ (pl y) ξ) : ℂ)) volume := by
    have : Continuous fun y : ℝ × ℝ => pl y := by unfold pl; fun_prop
    have := Real.continuous_fourierChar
    exact (by fun_prop : Continuous fun y : ℝ × ℝ =>
      (𝐞 (-inner ℝ (pl y) ξ) : ℂ)).aestronglyMeasurable
  refine integral_sub ?_ ?_
  · exact hK.bdd_mul (c := 1) hc (Filter.Eventually.of_forall fun y => by simp)
  · exact hL.bdd_mul (c := 1) hc (Filter.Eventually.of_forall fun y => by simp)

/-- symbol of a difference of two box kernels. -/
theorem sym3_box_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ξ : R3) :
    sym3 (scaleK a a kB kB - scaleK b b kB kB) ξ = ((symP a ξ - symP b ξ : ℝ) : ℂ) := by
  rw [sym3_sub (integrable_scaleK' ha ha integrable_kB integrable_kB)
    (integrable_scaleK' hb hb integrable_kB integrable_kB), sym3_scaleK_kB ha,
    sym3_scaleK_kB hb]
  push_cast; ring

theorem fourier_planeConv_box_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : R3 → ℂ}
    (hf : Integrable f) (hfm : Measurable f) (ξ : R3) :
    𝓕 (planeConv (scaleK a a kB kB - scaleK b b kB kB) f) ξ =
      ((symP a ξ - symP b ξ : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [fourier_planeConv ((integrable_scaleK' ha ha integrable_kB integrable_kB).sub
    (integrable_scaleK' hb hb integrable_kB integrable_kB))
    ((measurable_scaleK measurable_kB measurable_kB).sub
      (measurable_scaleK measurable_kB measurable_kB)) hf hfm ξ]
  rw [← sym3_box_sub ha hb]; rfl

/-! ## Support facts -/

/-- `supp` of the `lpK` symbol: the plane frequencies lie in `κ/2 < max`, `|·| < 2κ`. -/
theorem lpK_symbol_support {κ : ℝ} (hκ : 0 < κ) {ζ : R3}
    (h : symP κ ζ - symP (κ / 2) ζ ≠ 0) :
    (κ / 2 < |inner ℝ (ev 0) ζ| ∨ κ / 2 < |inner ℝ (ev 1) ζ|) ∧
      |inner ℝ (ev 0) ζ| < 2 * κ ∧ |inner ℝ (ev 1) ζ| < 2 * κ := by
  have hk2 : 0 < κ / 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply h
    rw [symP_eq_one hκ (by linarith [hc.1]) (by linarith [hc.2]), symP_eq_one hk2 hc.1 hc.2]
    ring
  · by_contra hc
    push Not at hc
    apply h
    rw [symP_eq_zero hκ (Or.inl hc), symP_eq_zero hk2 (Or.inl (by linarith))]; ring
  · by_contra hc
    push Not at hc
    apply h
    rw [symP_eq_zero hκ (Or.inr hc), symP_eq_zero hk2 (Or.inr (by linarith))]; ring

/-- the shell kernel `W` has symbol `1` on `3κ/8 ≤ max`, `|·| ≤ 3κ`. -/
theorem W_symbol_eq_one {κ : ℝ} (hκ : 0 < κ) {η : R3}
    (hm : κ / 8 ≤ |inner ℝ (ev 0) η| ∨ κ / 8 ≤ |inner ℝ (ev 1) η|)
    (h0 : |inner ℝ (ev 0) η| ≤ 3 * κ) (h1 : |inner ℝ (ev 1) η| ≤ 3 * κ) :
    symP (3 * κ) η - symP (κ / 16) η = 1 := by
  rw [symP_eq_one (by positivity) h0 h1, symP_eq_zero (by positivity)
    (by rcases hm with hm | hm
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))]
  ring

/-- the shell kernel's symbol is supported in `shellS κ`. -/
theorem W_symbol_support {κ : ℝ} (hκ : 0 < κ) {η : R3}
    (h : symP (3 * κ) η - symP (κ / 16) η ≠ 0) : η ∈ shellS κ := by
  have h3 : 0 < 3 * κ := by positivity
  have h16 : 0 < κ / 16 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    simp only [not_or, not_le] at hc
    apply h
    rw [symP_eq_one h3 (by linarith [hc.1]) (by linarith [hc.2]),
      symP_eq_one h16 hc.1.le hc.2.le]
    ring
  · by_contra hc
    push Not at hc
    apply h
    rw [symP_eq_zero h3 (Or.inl (by linarith)), symP_eq_zero h16 (Or.inl (by linarith))]; ring
  · by_contra hc
    push Not at hc
    apply h
    rw [symP_eq_zero h3 (Or.inr (by linarith)), symP_eq_zero h16 (Or.inr (by linarith))]; ring

/-- `sliceP 2` at height `b` in line coordinates. -/
theorem sliceP_two_hgt (F : R3 → ℂ) (b : ℝ) :
    sliceP 2 F (hgt b) = ∫⁻ p : ℝ × ℝ, ‖F (lpt p.1 p.2 b)‖ₑ ^ 2 := by
  unfold sliceP
  simp_rw [hgt_sub_pl_eq, ENNReal.rpow_two]
  have hn := lintegral_neg_eq_self (fun y : ℝ × ℝ => ‖F (lpt y.1 y.2 b)‖ₑ ^ 2) (μ := volume)
  simp only [Prod.fst_neg, Prod.snd_neg] at hn
  exact hn

/-- `∫_b sliceP 2 g (hgt b) = ‖g‖²₂`. -/
theorem lintegral_sliceP_two_hgt {g : R3 → ℂ} (hg : Measurable g) :
    ∫⁻ b, sliceP 2 g (hgt b) = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  rw [lintegral_eq_slices ((hg.eNorm.pow_const 2))]
  unfold sliceP
  simp_rw [ENNReal.rpow_two]

/-! ## Case (III) -/

/-- (III) high plane frequencies of `f` against a small box. -/
theorem lintegral_box_highmul_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ l κ : ℝ}, 0 < μ → 0 < l →
    8 * μ ≤ κ → 8 * l ≤ κ → ∀ {f h : R3 → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M) →
    ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (lpK κ) f x * h x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * μ * l / κ ^ 2) * M * ∫⁻ ξ in shellS κ, ‖𝓕 h ξ‖ₑ ^ 2 := by
  obtain ⟨C0, hC0, hD12⟩ := lintegral_box_le_L1
  refine ⟨C0 * (4 / π ^ 2), by positivity, ?_⟩
  intro μ l κ hμ hl hμκ hlκ f h hf hfc hh hhc M hM
  have hκ : 0 < κ := by linarith
  have hk2 : 0 < κ / 2 := by positivity
  have h3 : 0 < 3 * κ := by positivity
  have h16 : 0 < κ / 16 := by positivity
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ × ℝ → ℂ,
      W = scaleK (3 * κ) (3 * κ) kB kB - scaleK (κ / 16) (κ / 16) kB kB := ⟨_, rfl⟩
  have hW : Integrable W := by
    rw [hWdef]; exact (integrable_scaleK' h3 h3 integrable_kB integrable_kB).sub
      (integrable_scaleK' h16 h16 integrable_kB integrable_kB)
  have hWm : Measurable W := by
    rw [hWdef]; exact (measurable_scaleK measurable_kB measurable_kB).sub
      (measurable_scaleK measurable_kB measurable_kB)
  have hf1 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hh1 : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhc
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨u, hudef⟩ : ∃ u : R3 → ℂ, u = planeConv (lpK κ) f := ⟨_, rfl⟩
  have hu : Continuous u := by
    rw [hudef]; exact continuous_planeConv (integrable_lpK hκ) hf.continuous hMf
  have hu1 : Integrable u := by
    rw [hudef]
    exact HabermanLpchiaL13D.integrable_planeConv (integrable_lpK hκ) (measurable_lpK κ) hf1
      hf.continuous.measurable
  have huM : ∀ x, ‖u x‖ ≤ (∫ y, ‖lpK κ y‖) * Mf := fun x => by
    rw [hudef]; exact norm_planeConv_le (integrable_lpK hκ) hMf x
  have hFu : ∀ ζ, 𝓕 u ζ = ((symP κ ζ - symP (κ / 2) ζ : ℝ) : ℂ) * 𝓕 f ζ := fun ζ => by
    rw [hudef]; exact fourier_planeConv_box_sub hκ hk2 hf1 hf.continuous.measurable ζ
  have hFu1 : Integrable (𝓕 u) := by
    rw [funext hFu]
    refine (integrable_fourier_cc hf hfc).bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall
      fun ζ => ?_)
    · exact (Complex.continuous_ofReal.comp
        (continuous_symP.sub continuous_symP)).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_symP_sub_le _ _ _
  obtain ⟨hn, hndef⟩ : ∃ hn : R3 → ℂ, hn = planeConv W h := ⟨_, rfl⟩
  have hn1 : Integrable hn := by
    rw [hndef]; exact HabermanLpchiaL13D.integrable_planeConv hW hWm hh1 hh.continuous.measurable
  have hnc : Continuous hn := by rw [hndef]; exact continuous_planeConv hW hh.continuous hMh
  have hnM : ∀ x, ‖hn x‖ ≤ (∫ y, ‖W y‖) * Mh := fun x => by
    rw [hndef]; exact norm_planeConv_le hW hMh x
  have hFn : ∀ η, 𝓕 hn η = ((symP (3 * κ) η - symP (κ / 16) η : ℝ) : ℂ) * 𝓕 h η := fun η => by
    rw [hndef, hWdef]; exact fourier_planeConv_box_sub h3 h16 hh1 hh.continuous.measurable η
  -- Step 1: on the box only `hn` matters.
  have hA : ∀ ξ ∈ boxS μ l, 𝓕 (fun x => u x * h x) ξ = 𝓕 (fun x => u x * hn x) ξ := by
    intro ξ hξ
    rw [fourier_mul_eq_integral hu hu1 hFu1 hh1, fourier_mul_eq_integral hu hu1 hFu1 hn1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    by_cases h0 : symP κ ζ - symP (κ / 2) ζ = 0
    · change 𝓕 u ζ * 𝓕 h (ξ - ζ) = 𝓕 u ζ * 𝓕 hn (ξ - ζ)
      rw [hFu, h0]; simp
    · obtain ⟨hm, hz0, hz1⟩ := lpK_symbol_support hκ h0
      have a0 := abs_sub (inner ℝ (ev 0) ξ) (inner ℝ (ev 0) ζ)
      have a1 := abs_sub (inner ℝ (ev 1) ξ) (inner ℝ (ev 1) ζ)
      have b0 := abs_sub_abs_le_abs_sub (inner ℝ (ev 0) ζ) (inner ℝ (ev 0) ξ)
      have b1 := abs_sub_abs_le_abs_sub (inner ℝ (ev 1) ζ) (inner ℝ (ev 1) ξ)
      rw [abs_sub_comm] at b0 b1
      have e : symP (3 * κ) (ξ - ζ) - symP (κ / 16) (ξ - ζ) = 1 := by
        refine W_symbol_eq_one hκ ?_ ?_ ?_ <;> simp only [inner_sub_right]
        · rcases hm with hm | hm
          · exact Or.inl (by linarith [hξ.1])
          · exact Or.inr (by linarith [hξ.2])
        · linarith [hξ.1]
        · linarith [hξ.2]
      change 𝓕 u ζ * 𝓕 h (ξ - ζ) = 𝓕 u ζ * 𝓕 hn (ξ - ζ)
      rw [hFn, e]; simp
  -- Step 2: box Bernstein, then Cauchy–Schwarz on each plane.
  have hp1 : Integrable (fun x => u x * hn x) :=
    hn1.bdd_mul (c := (∫ y, ‖lpK κ y‖) * Mf) hu.aestronglyMeasurable
      (Filter.Eventually.of_forall huM)
  have hpm : Measurable (fun x => u x * hn x) := (hu.mul hnc).measurable
  have hn2 : MemLp hn 2 := memLp_two_of_bound hn1 hnM
  have hS : ∀ b, sliceP 2 u (hgt b) ≤ ENNReal.ofReal ((2 / (π * κ)) ^ 2) * M := fun b => by
    rw [hudef]
    exact (sliceP_lpK_le hκ hf hfc b).trans (mul_le_mul_of_nonneg_left (hM b) bot_le)
  have hmix : mixL2L1Plane (fun x => u x * hn x) ≤
      ENNReal.ofReal ((2 / (π * κ)) ^ 2) * M * ∫⁻ b, sliceP 2 hn (hgt b) := by
    unfold mixL2L1Plane
    have hb : ∀ b, (∫⁻ p : ℝ × ℝ, ‖u (lpt p.1 p.2 b) * hn (lpt p.1 p.2 b)‖ₑ) ^ 2 ≤
        ENNReal.ofReal ((2 / (π * κ)) ^ 2) * M * sliceP 2 hn (hgt b) := by
      intro b
      have hum : Measurable fun p : ℝ × ℝ => ‖u (lpt p.1 p.2 b)‖ₑ :=
        hu.measurable.eNorm.comp (continuous_lpt_plane b).measurable
      have hnm : Measurable fun p : ℝ × ℝ => ‖hn (lpt p.1 p.2 b)‖ₑ :=
        hnc.measurable.eNorm.comp (continuous_lpt_plane b).measurable
      simp_rw [eNorm_mul]
      refine (sq_lintegral_mul_le hum.aemeasurable hnm.aemeasurable).trans ?_
      rw [← sliceP_two_hgt, ← sliceP_two_hgt]
      exact mul_le_mul_of_nonneg_right (hS b) bot_le
    refine (lintegral_mono hb).trans (le_of_eq ?_)
    exact lintegral_const_mul _ (measurable_sliceP_hgt hnc.measurable.eNorm)
  -- Step 3: Plancherel for `hn`; its symbol is `≤ 1` and supported in the shell.
  have hshell : ∫⁻ b, sliceP 2 hn (hgt b) ≤ ∫⁻ ξ in shellS κ, ‖𝓕 h ξ‖ₑ ^ 2 := by
    rw [lintegral_sliceP_two_hgt hnc.measurable, lintegral_sq_eq_fourier3 hn1 hn2,
      ← lintegral_indicator (measurableSet_shellS κ)]
    refine lintegral_mono fun η => ?_
    rw [hFn, eNorm_mul]
    set c : ℝ := symP (3 * κ) η - symP (κ / 16) η with hc
    by_cases hη : η ∈ shellS κ
    · rw [Set.indicator_of_mem hη]
      have hb : ‖(c : ℂ)‖ₑ ≤ 1 := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (abs_symP_sub_le _ _ _)
      calc (‖(c : ℂ)‖ₑ * ‖𝓕 h η‖ₑ) ^ 2 ≤ (1 * ‖𝓕 h η‖ₑ) ^ 2 := by gcongr
        _ = ‖𝓕 h η‖ₑ ^ 2 := by rw [one_mul]
    · rw [Set.indicator_of_notMem hη]
      have hz : c = 0 := by
        by_contra hz; exact hη (W_symbol_support hκ hz)
      rw [hz]; simp
  calc ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (lpK κ) f x * h x) ξ‖ₑ ^ 2
      = ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => u x * hn x) ξ‖ₑ ^ 2 := by
        rw [← hudef]
        exact setLIntegral_congr_fun (measurableSet_boxS μ l) fun ξ hξ => by rw [hA ξ hξ]
    _ ≤ ENNReal.ofReal (C0 * μ * l) * mixL2L1Plane (fun x => u x * hn x) := hD12 hμ hl hp1 hpm
    _ ≤ ENNReal.ofReal (C0 * μ * l) * (ENNReal.ofReal ((2 / (π * κ)) ^ 2) * M *
          ∫⁻ ξ in shellS κ, ‖𝓕 h ξ‖ₑ ^ 2) := by
        gcongr
        exact hmix.trans (mul_le_mul_of_nonneg_left hshell bot_le)
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 3
        field_simp
        ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
