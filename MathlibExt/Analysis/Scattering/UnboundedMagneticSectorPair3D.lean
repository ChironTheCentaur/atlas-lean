/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
public import MathlibExt.Analysis.Scattering.HabermanSectorFourier3D

/-!
# Unbounded magnetic stability, rung MS2: the sector bound `HabSectorPair` is proved

`habSectorPair : HabSectorPair sectorConst`, `sectorConst = 343^{1/2} (48/(2π)²)^{1/3}`.
Not Haberman's angular sectors and mixed norms: cut frequency space into cubes of side `λ`
(frame coordinates). Each cube meets the band `{habMod ≤ μ}` in volume `≤ 48 λ (μ/2π)²` (SP3),
so the volume Bernstein (SP2) gives `‖f_c‖₆ ≤ (48 λ (μ/2π)²)^{1/3} ‖f_c‖₂`. The `v`-side may be
cut to the `7³` neighbouring cubes (SP1, Fourier-support separation, `‖ξ‖ ≤ 2λ` on `Â`).
Cauchy–Schwarz over cubes gives the bound. The hypothesis `λ² ≤ μτ` is not used.

`habU1i_of_gain`: Lemma U1(i) on every frame, conditional only on `HabShellGain`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanSectorFourier3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem enorm_indicator_sq (E : Set R3) (U : R3 → ℂ) (ξ : R3) :
    ‖E.indicator U ξ‖ₑ ^ 2 = E.indicator (fun ξ => ‖U ξ‖ₑ ^ 2) ξ := by
  by_cases h : ξ ∈ E <;> simp [h]

theorem eLpNorm_fourierInv_indicator_sq {E : Set R3} (hE : MeasurableSet E) {U : R3 → ℂ}
    (hU : Integrable U) (hU2 : MemLp U 2) :
    eLpNorm (𝓕⁻ (E.indicator U)) 2 volume ^ 2 = ∫⁻ ξ, E.indicator (fun ξ => ‖U ξ‖ₑ ^ 2) ξ := by
  rw [eLpNorm_fourierInv_two_eq (hU.indicator hE) (hU2.indicator hE.nullMeasurableSet),
    eLpNorm_two_pow (hU.indicator hE).aestronglyMeasurable]
  simp_rw [enorm_indicator_sq]

/-- **Orthogonality of the cube pieces.** -/
theorem sum_sq_cubes_le {τ ℓ : ℝ} (F : HabFrame) (C : Finset (Fin 3 → ℤ)) {E : Set R3}
    (hE : MeasurableSet E) {U : R3 → ℂ} (hU : Integrable U) (hU2 : MemLp U 2) :
    ∑ c ∈ C, eLpNorm (𝓕⁻ ((habCube τ F ℓ c ∩ E).indicator U)) 2 volume ^ 2 ≤
      eLpNorm (𝓕⁻ (E.indicator U)) 2 volume ^ 2 := by
  have hm : AEMeasurable (fun ξ => ‖U ξ‖ₑ ^ 2) volume :=
    (hU.aestronglyMeasurable.eNorm.pow_const 2)
  simp_rw [eLpNorm_fourierInv_indicator_sq ((measurableSet_habCube τ F ℓ _).inter hE) hU hU2,
    eLpNorm_fourierInv_indicator_sq hE hU hU2]
  rw [← lintegral_finsetSum' _ fun c _ =>
    hm.indicator ((measurableSet_habCube τ F ℓ c).inter hE)]
  refine lintegral_mono fun ξ => ?_
  rw [sum_indicator_habCube]
  split_ifs <;> simp

/-- **At most 343 neighbourhoods overlap.** -/
theorem sum_sq_nbhd_le {τ ℓ : ℝ} (F : HabFrame) (C : Finset (Fin 3 → ℤ)) {E : Set R3}
    (hE : MeasurableSet E) {W : R3 → ℂ} (hW : Integrable W) (hW2 : MemLp W 2) :
    ∑ c ∈ C, eLpNorm (𝓕⁻ ((habNbhd τ F ℓ c ∩ E).indicator W)) 2 volume ^ 2 ≤
      343 * eLpNorm (𝓕⁻ (E.indicator W)) 2 volume ^ 2 := by
  have hm : AEMeasurable (fun ξ => ‖W ξ‖ₑ ^ 2) volume :=
    (hW.aestronglyMeasurable.eNorm.pow_const 2)
  simp_rw [eLpNorm_fourierInv_indicator_sq ((measurableSet_habNbhd τ F ℓ _).inter hE) hW hW2,
    eLpNorm_fourierInv_indicator_sq hE hW hW2]
  rw [← lintegral_finsetSum' _ fun c _ =>
    hm.indicator ((measurableSet_habNbhd τ F ℓ c).inter hE),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun ξ => ?_
  have hsplit : ∀ c, (habNbhd τ F ℓ c ∩ E).indicator (fun ξ => ‖W ξ‖ₑ ^ 2) ξ =
      (habNbhd τ F ℓ c).indicator 1 ξ * E.indicator (fun ξ => ‖W ξ‖ₑ ^ 2) ξ := by
    intro c
    by_cases h1 : ξ ∈ habNbhd τ F ℓ c <;> by_cases h2 : ξ ∈ E <;> simp [h1, h2]
  simp_rw [hsplit]
  rw [← Finset.sum_mul]
  exact mul_le_mul' (sum_indicator_habNbhd_le τ F ℓ C ξ) le_rfl

theorem memLp_fourierInv_two {a : R3 → ℂ} (ha : Integrable a) (ha2 : MemLp a 2) :
    MemLp (𝓕⁻ a) 2 :=
  memLp_iff.2 (by rw [eLpNorm_fourierInv_two_eq ha ha2]; exact ha2)

theorem norm_fourierInv_le {H : R3 → ℂ} (x : R3) : ‖𝓕⁻ H x‖ ≤ ∫ ξ, ‖H ξ‖ := by
  rw [Real.fourierInv_eq_fourier_neg]; exact Real.norm_fourier_le_integral_norm H _

theorem integrable_triple {H f g : R3 → ℂ} (hH : Integrable H) (hf : MemLp f 2)
    (hg : MemLp g 2) : Integrable fun x => 𝓕⁻ H x * f x * conj (g x) := by
  have hA : Continuous (𝓕⁻ H) := by
    have : 𝓕⁻ H = fun x => 𝓕 H (-x) := funext fun x => Real.fourierInv_eq_fourier_neg H x
    rw [this]; exact (continuous_fourier_of_integrable hH).comp continuous_neg
  have hfg : Integrable fun x => f x * conj (g x) :=
    hf.integrable_mul (p := 2) (q := 2) (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hg)
  have := hfg.bdd_mul (c := ∫ ξ, ‖H ξ‖) hA.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_fourierInv_le x)
  simpa [mul_assoc] using this

/-- **One cube.** The `v`-side may be cut down to the neighbourhood of the cube (SP1), then
Hölder `L³ · L⁶ · L²` and the volume Bernstein (SP2). -/
theorem cube_pair_le {τ lam K : ℝ} (hlam : 0 < lam) (F : HabFrame) {H : R3 → ℂ}
    (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0) {S T : Set R3}
    (hSm : MeasurableSet S) (hTm : MeasurableSet T) {U W : R3 → ℂ} (hU : Integrable U)
    (hU2 : MemLp U 2) (hUb : ∀ ξ, ‖U ξ‖ ≤ K) (hW : Integrable W) (hW2 : MemLp W 2)
    (c : Fin 3 → ℤ) :
    ‖∫ x, 𝓕⁻ H x * 𝓕⁻ ((habCube τ F lam c ∩ S).indicator U) x * conj (𝓕⁻ (T.indicator W) x)‖ₑ ≤
      eLpNorm (𝓕⁻ H) 3 volume * (volume (habCube τ F lam c ∩ S) ^ (1 / 3 : ℝ) *
        eLpNorm (𝓕⁻ ((habCube τ F lam c ∩ S).indicator U)) 2 volume) *
        eLpNorm (𝓕⁻ ((habNbhd τ F lam c ∩ T).indicator W)) 2 volume := by
  set E := habCube τ F lam c ∩ S
  have hE : MeasurableSet E := (measurableSet_habCube τ F lam c).inter hSm
  set N := habNbhd τ F lam c
  have hN : MeasurableSet N := measurableSet_habNbhd τ F lam c
  set a := E.indicator U
  set bN := (N ∩ T).indicator W
  set bR := (Nᶜ ∩ T).indicator W
  have ha : Integrable a := hU.indicator hE
  have ha2 : MemLp a 2 := hU2.indicator hE.nullMeasurableSet
  have hbN : Integrable bN := hW.indicator (hN.inter hTm)
  have hbN2 : MemLp bN 2 := hW2.indicator (hN.inter hTm).nullMeasurableSet
  have hbR : Integrable bR := hW.indicator (hN.compl.inter hTm)
  have hbR2 : MemLp bR 2 := hW2.indicator (hN.compl.inter hTm).nullMeasurableSet
  have hsplit : T.indicator W = bN + bR := by
    funext ζ
    by_cases h1 : ζ ∈ N <;> by_cases h2 : ζ ∈ T <;> simp [bN, bR, h1, h2]
  have hg : 𝓕⁻ (T.indicator W) = 𝓕⁻ bN + 𝓕⁻ bR := by
    rw [hsplit]; exact fourierInv_add_of_integrable hbN hbR
  have hf2 := memLp_fourierInv_two ha ha2
  have hI1 := integrable_triple hH hf2 (memLp_fourierInv_two hbN hbN2)
  have hI2 := integrable_triple hH hf2 (memLp_fourierInv_two hbR hbR2)
  have hzero : ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ bR x) = 0 := by
    refine integral_fourierInv_triple_eq_zero hH ha (K := K) (fun ξ => ?_) hbR hbR2 ?_
    · exact (norm_indicator_le_norm_self U ξ).trans (hUb ξ)
    · intro η ζ hη hζ
      have hηE : η ∈ E := Set.mem_of_indicator_ne_zero hη
      have hζN : ζ ∈ Nᶜ ∩ T := Set.mem_of_indicator_ne_zero hζ
      have := lt_norm_sub_of_notMem_habNbhd hlam F hηE.1 hζN.1
      exact hHs _ (by linarith)
  have heq : ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ (T.indicator W) x) =
      ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ bN x) := by
    rw [hg]
    simp only [Pi.add_apply, map_add, mul_add]
    rw [integral_add hI1 hI2, hzero, add_zero]
  rw [heq]
  have hAm : AEStronglyMeasurable (𝓕⁻ H) volume := by
    have : 𝓕⁻ H = fun x => 𝓕 H (-x) := funext fun x => Real.fourierInv_eq_fourier_neg H x
    rw [this]
    exact ((continuous_fourier_of_integrable hH).comp continuous_neg).aestronglyMeasurable
  calc ‖∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ bN x)‖ₑ
      ≤ ∫⁻ x, ‖𝓕⁻ H x‖ₑ * ‖𝓕⁻ a x‖ₑ * ‖𝓕⁻ bN x‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        congr 1; funext x
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (conj _), Complex.norm_conj, ofReal_norm]
    _ ≤ eLpNorm (𝓕⁻ H) 3 volume * eLpNorm (𝓕⁻ a) 6 volume * eLpNorm (𝓕⁻ bN) 2 volume :=
        lintegral_mul3_le hAm hf2.aestronglyMeasurable
          (memLp_fourierInv_two hbN hbN2).aestronglyMeasurable
    _ ≤ _ := by
        gcongr
        exact eLpNorm_fourierInv_six_le hE ha ha2 (fun ξ hξ => indicator_of_notMem hξ _)

/-- The constant of the sector bound: `343^{1/2} (48/(2π)²)^{1/3}`. -/
def sectorConst : ℝ := 343 ^ (1 / 2 : ℝ) * (48 / (2 * Real.pi) ^ 2) ^ (1 / 3 : ℝ)

theorem sectorConst_nonneg : 0 ≤ sectorConst := by unfold sectorConst; positivity

theorem sector_scale_eq {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    ENNReal.ofReal (48 * lam * (μ / (2 * Real.pi)) ^ 2) ^ (1 / 3 : ℝ) * (343 : ℝ≥0∞) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (sectorConst * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    show (343 : ℝ≥0∞) = ENNReal.ofReal 343 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : 48 * lam * (μ / (2 * Real.pi)) ^ 2 = 48 / (2 * Real.pi) ^ 2 * lam * μ ^ 2 := by
    field_simp
  rw [h1, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  have h2 : (μ ^ 2) ^ (1 / 3 : ℝ) = μ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]; norm_num
  rw [h2, sectorConst]; ring

/-- **`HabSectorPair` holds** (with constant `sectorConst`; the hypothesis `λ² ≤ μτ` is not
used). Route: cubes of side `λ` (`HANDOFF_SECTOR.md`). -/
theorem habSectorPair : HabSectorPair sectorConst := by
  intro τ lam μ F H S T u v hτ hlam hμ h8 hSm hTm hS hT hH hHs _
  set U : R3 → ℂ := ⇑(𝓕 u : 𝓢(R3, ℂ))
  set W : R3 → ℂ := ⇑(𝓕 v : 𝓢(R3, ℂ))
  have hU : Integrable U := (𝓕 u : 𝓢(R3, ℂ)).integrable
  have hU2 : MemLp U 2 := (𝓕 u : 𝓢(R3, ℂ)).memLp 2
  have hUb : ∀ ξ, ‖U ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕 u : 𝓢(R3, ℂ)) :=
    fun ξ => SchwartzMap.norm_le_seminorm ℝ _ ξ
  have hW : Integrable W := (𝓕 v : 𝓢(R3, ℂ)).integrable
  have hW2 : MemLp W 2 := (𝓕 v : 𝓢(R3, ℂ)).memLp 2
  set C := cubeBox (⌈(τ / (2 * Real.pi) + μ / (2 * Real.pi)) / lam⌉ + 1)
  set p : (Fin 3 → ℤ) → R3 → ℂ := fun c => (habCube τ F lam c ∩ S).indicator U
  have hp : ∀ c, Integrable (p c) := fun c =>
    hU.indicator ((measurableSet_habCube τ F lam c).inter hSm)
  have hdec : S.indicator U = ∑ c ∈ C, p c := by
    funext ξ
    rw [Finset.sum_apply]
    simp only [p]
    rw [sum_indicator_habCube]
    split_ifs with h
    · rfl
    · by_cases hξ : ξ ∈ S
      · exact absurd (cubeIdx_mem_cubeBox hμ h8 hlam F (hS hξ)) h
      · simp [hξ]
  set g := 𝓕⁻ (T.indicator W)
  have hg2 : MemLp g 2 :=
    memLp_fourierInv_two (hW.indicator hTm) (hW2.indicator hTm.nullMeasurableSet)
  have hsum : ∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator U) x * conj (g x) =
      ∑ c ∈ C, ∫ x, 𝓕⁻ H x * 𝓕⁻ (p c) x * conj (g x) := by
    rw [hdec, fourierInv_finset_sum C p fun c _ => hp c]
    simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    exact integral_finsetSum C fun c _ =>
      integrable_triple hH (memLp_fourierInv_two (hp c)
        (hU2.indicator ((measurableSet_habCube τ F lam c).inter hSm).nullMeasurableSet)) hg2
  set V := ENNReal.ofReal (48 * lam * (μ / (2 * Real.pi)) ^ 2)
  set x : (Fin 3 → ℤ) → ℝ≥0∞ := fun c => eLpNorm (𝓕⁻ (p c)) 2 volume
  set y : (Fin 3 → ℤ) → ℝ≥0∞ := fun c =>
    eLpNorm (𝓕⁻ ((habNbhd τ F lam c ∩ T).indicator W)) 2 volume
  have hV : ∀ c, volume (habCube τ F lam c ∩ S) ≤ V := by
    intro c
    refine (measure_mono ?_).trans (volume_habCube_inter_le hμ h8 hlam F c)
    exact Set.inter_subset_inter_right _ hS
  have hx : (∑ c ∈ C, x c ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ eLpNorm (𝓕⁻ (S.indicator U)) 2 volume := by
    have h := sum_sq_cubes_le (τ := τ) (ℓ := lam) F C hSm hU hU2
    simp_rw [ENNReal.rpow_two]
    calc (∑ c ∈ C, x c ^ 2) ^ (1 / 2 : ℝ)
        ≤ (eLpNorm (𝓕⁻ (S.indicator U)) 2 volume ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hy : (∑ c ∈ C, y c ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (343 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm g 2 volume := by
    have h := sum_sq_nbhd_le (τ := τ) (ℓ := lam) F C hTm hW hW2
    simp_rw [ENNReal.rpow_two]
    calc (∑ c ∈ C, y c ^ 2) ^ (1 / 2 : ℝ)
        ≤ (343 * eLpNorm g 2 volume ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]; norm_num
  rw [hsum]
  calc ‖∑ c ∈ C, ∫ x, 𝓕⁻ H x * 𝓕⁻ (p c) x * conj (g x)‖ₑ
      ≤ ∑ c ∈ C, ‖∫ x, 𝓕⁻ H x * 𝓕⁻ (p c) x * conj (g x)‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ c ∈ C, eLpNorm (𝓕⁻ H) 3 volume * V ^ (1 / 3 : ℝ) * (x c * y c) := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine (cube_pair_le hlam F hH hHs hSm hTm hU hU2 hUb hW hW2 c).trans ?_
        calc eLpNorm (𝓕⁻ H) 3 volume * (volume (habCube τ F lam c ∩ S) ^ (1 / 3 : ℝ) * x c) * y c
            ≤ eLpNorm (𝓕⁻ H) 3 volume * (V ^ (1 / 3 : ℝ) * x c) * y c := by gcongr; exact hV c
          _ = _ := by ring
    _ = eLpNorm (𝓕⁻ H) 3 volume * V ^ (1 / 3 : ℝ) * ∑ c ∈ C, x c * y c := by
        rw [Finset.mul_sum]
    _ ≤ eLpNorm (𝓕⁻ H) 3 volume * V ^ (1 / 3 : ℝ) *
          ((∑ c ∈ C, x c ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑ c ∈ C, y c ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact ENNReal.inner_le_Lp_mul_Lq C x y Real.HolderConjugate.two_two
    _ ≤ eLpNorm (𝓕⁻ H) 3 volume * V ^ (1 / 3 : ℝ) *
          (eLpNorm (𝓕⁻ (S.indicator U)) 2 volume * ((343 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            eLpNorm g 2 volume)) := by gcongr
    _ = (V ^ (1 / 3 : ℝ) * (343 : ℝ≥0∞) ^ (1 / 2 : ℝ)) * eLpNorm (𝓕⁻ H) 3 volume *
          eLpNorm (𝓕⁻ (S.indicator U)) 2 volume * eLpNorm g 2 volume := by ring
    _ = _ := by rw [sector_scale_eq hlam hμ]

/-- **Lemma U1(i) on every frame, conditional only on the shell gain.** -/
theorem habU1i_of_gain {a C τ lam : ℝ} (hg : HabShellGain a C) (ha14 : 1 / 4 < a)
    (ha2 : a ≤ 1 / 2) (hC : 0 ≤ C) (hτ8 : 8 ≤ τ) (hlam : 0 < lam) (F : HabFrame) {H : R3 → ℂ}
    (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0)
    (hA3 : eLpNorm (𝓕⁻ H) 3 volume ≠ ⊤) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      ENNReal.ofReal (u1Const a C sectorConst * (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ))) *
        eLpNorm (𝓕⁻ H) 3 volume * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ) :=
  habU1i hg ha14 ha2 hC habSectorPair sectorConst_nonneg hτ8 hlam F hH hHs hA3 u v

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
