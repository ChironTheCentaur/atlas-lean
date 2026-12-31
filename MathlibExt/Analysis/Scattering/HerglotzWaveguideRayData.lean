/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-! # Herglotz–Wiechert inversion and a waveguide blind zone, for radial ray-integral data

A radial medium `n(r)` on the ball of radius `R`, with `ρ(r) = r n(r)`. For the ray parameter
`p`, the rays from the boundary turn at the outermost radius `turn n R p` where `ρ ≤ p`. The
classical ray integrals, both over `turn n R p < r < R`, are the angle
`rayAngle n R p = 2p ∫ dr / (r √(ρ² - p²))` and the time
`rayTime n R p = 2 ∫ ρ² dr / (r √(ρ² - p²))`.

* `abel_kernel_eq_pi`: `∫_s^u 2p / (√(p² - s²) √(u² - p²)) dp = π`, the kernel identity behind
  Abel's integral equation (N. H. Abel, J. reine angew. Math. 1 (1826) 153–157).
* `herglotz_wiechert_inversion`: when `ρ` is strictly increasing (Herglotz's condition),
  `log (R / r₀) = π⁻¹ ∫_{ρ(r₀)}^{ρ(R)} rayAngle(p) / √(p² - ρ(r₀)²) dp`.
* `rayAngle_determines_index`: so the angle data determine `n` on `[0, R]`
  (G. Herglotz, Phys. Z. 8 (1907) 145–147; E. Wiechert and L. Geiger 1910).
* `waveguide_blind_zone`: without Herglotz's condition two different continuous media can have the
  same angle and time data for every `p` (a low-velocity layer, after Gerver–Markushevich 1966);
  so `herglotz_condition_needed`.

All of this is classical. These are statements about the ray INTEGRALS: nothing here derives them
from the geodesics of `n(r)² |dx|²` in 3D. `rayAngle` and `rayTime` are Bochner integrals (`0` where
the `r`-integral diverges), and the theorems hold with that reading. Uniqueness from the times and
Benndorf's relation are in `HerglotzBenndorfTravelTime`. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

/-- `ρ(r) = r n(r)`. -/
def rho (n : ℝ → ℝ) (r : ℝ) : ℝ := r * n r

/-- The outermost turning radius of the rays with parameter `p`. -/
def turn (n : ℝ → ℝ) (R p : ℝ) : ℝ := sSup {r | r ∈ Icc 0 R ∧ rho n r ≤ p}

/-- The angle (epicentral distance) ray integral. -/
def rayAngle (n : ℝ → ℝ) (R p : ℝ) : ℝ :=
  2 * p * ∫ r in Ioo (turn n R p) R, 1 / (r * √(rho n r ^ 2 - p ^ 2))

/-- The time ray integral. -/
def rayTime (n : ℝ → ℝ) (R p : ℝ) : ℝ :=
  2 * ∫ r in Ioo (turn n R p) R, rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2))

/-! ## The Abel kernel -/

/-- The antiderivative of the Abel kernel. -/
def abelF (s u p : ℝ) : ℝ := arcsin ((2 * p ^ 2 - s ^ 2 - u ^ 2) / (u ^ 2 - s ^ 2))

theorem abelF_hasDerivAt {s u p : ℝ} (hs : 0 ≤ s) (hp : p ∈ Ioo s u) :
    HasDerivAt (abelF s u) (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) p := by
  obtain ⟨hsp, hpu⟩ := hp
  have hp0 : 0 < p := lt_of_le_of_lt hs hsp
  have hD : 0 < u ^ 2 - s ^ 2 := by nlinarith
  have ha : 0 < p ^ 2 - s ^ 2 := by nlinarith
  have hb : 0 < u ^ 2 - p ^ 2 := by nlinarith
  have hw1 : (2 * p ^ 2 - s ^ 2 - u ^ 2) / (u ^ 2 - s ^ 2) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hD.ne']; intro h; nlinarith
  have hwm1 : (2 * p ^ 2 - s ^ 2 - u ^ 2) / (u ^ 2 - s ^ 2) ≠ -1 := by
    rw [Ne, div_eq_iff hD.ne']; intro h; nlinarith
  have hinner : HasDerivAt (fun q => (2 * q ^ 2 - s ^ 2 - u ^ 2) / (u ^ 2 - s ^ 2))
      (4 * p / (u ^ 2 - s ^ 2)) p := by
    have := ((((hasDerivAt_pow 2 p).const_mul 2).sub_const (s ^ 2)).sub_const (u ^ 2)).div_const
      (u ^ 2 - s ^ 2)
    convert this using 1; push_cast; ring
  have h := (Real.hasDerivAt_arcsin hwm1 hw1).comp p hinner
  have hfun : abelF s u = arcsin ∘ fun q => (2 * q ^ 2 - s ^ 2 - u ^ 2) / (u ^ 2 - s ^ 2) := rfl
  rw [hfun]
  convert h using 1
  have hsa : 0 < √(p ^ 2 - s ^ 2) := sqrt_pos.2 ha
  have hsb : 0 < √(u ^ 2 - p ^ 2) := sqrt_pos.2 hb
  have e1 : (2 * √(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2) / (u ^ 2 - s ^ 2)) ^ 2 =
      4 * (p ^ 2 - s ^ 2) * (u ^ 2 - p ^ 2) / (u ^ 2 - s ^ 2) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, sq_sqrt ha.le, sq_sqrt hb.le]; ring
  have e2 : 1 - ((2 * p ^ 2 - s ^ 2 - u ^ 2) / (u ^ 2 - s ^ 2)) ^ 2 =
      4 * (p ^ 2 - s ^ 2) * (u ^ 2 - p ^ 2) / (u ^ 2 - s ^ 2) ^ 2 := by
    rw [div_pow]; field_simp; ring
  rw [e2, ← e1, sqrt_sq (by positivity)]
  field_simp
  ring

theorem abelF_continuous (s u : ℝ) : Continuous (abelF s u) := by
  unfold abelF; fun_prop

theorem abelF_right {s u : ℝ} (hsu : s ^ 2 < u ^ 2) : abelF s u u = π / 2 := by
  unfold abelF
  rw [show (2 * u ^ 2 - s ^ 2 - u ^ 2) / (u ^ 2 - s ^ 2) = 1 from by
    rw [div_eq_one_iff_eq (by linarith)]; ring]
  exact arcsin_one

theorem abelF_left {s u : ℝ} (hsu : s ^ 2 < u ^ 2) : abelF s u s = -(π / 2) := by
  unfold abelF
  rw [show (2 * s ^ 2 - s ^ 2 - u ^ 2) / (u ^ 2 - s ^ 2) = -1 from by
    rw [div_eq_iff (by linarith)]; ring]
  exact arcsin_neg_one

theorem abel_kernel_nonneg {s u p : ℝ} (hs : 0 ≤ s) (hp : p ∈ Ioo s u) :
    0 ≤ 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) := by
  have : 0 < p := lt_of_le_of_lt hs hp.1
  positivity

theorem abel_kernel_integrableOn {s u : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun p => 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) (Ioc s u) :=
  intervalIntegral.integrableOn_deriv_of_nonneg (abelF_continuous s u).continuousOn
    (fun _ hp => abelF_hasDerivAt hs hp) (fun _ hp => abel_kernel_nonneg hs hp)

/-- The Abel kernel integrates to `π` (Abel 1826). -/
theorem abel_kernel_eq_pi {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u) :
    ∫ p in s..u, 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) = π := by
  have hsq : s ^ 2 < u ^ 2 := by nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsu.le
    (abelF_continuous s u).continuousOn (fun _ hp => abelF_hasDerivAt hs hp)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsu.le).2 (abel_kernel_integrableOn hs)),
    abelF_right hsq, abelF_left hsq]
  ring

/-- The Abel kernel as a set integral over `Ioo`. -/
theorem abel_kernel_lintegral {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u) :
    ∫⁻ p in Ioo s u, ENNReal.ofReal (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) =
      ENNReal.ofReal π := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((abel_kernel_integrableOn hs).mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun _ hp => abel_kernel_nonneg hs hp)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsu.le,
    abel_kernel_eq_pi hs hsu]

/-! ## The turning radius under Herglotz's condition -/

/-- `ρ` clamped to `[0, R]`: continuous on all of `ℝ`, equal to `ρ` on `[0, R]`. -/
def rhoE (n : ℝ → ℝ) (R r : ℝ) : ℝ := rho n (max 0 (min R r))

theorem rhoE_eq {n : ℝ → ℝ} {R r : ℝ} (hr : r ∈ Icc 0 R) : rhoE n R r = rho n r := by
  unfold rhoE; rw [min_eq_right hr.2, max_eq_right hr.1]

theorem rhoE_continuous {n : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R)) :
    Continuous (rhoE n R) := by
  have hρ : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  exact hρ.comp_continuous (by fun_prop) fun r => ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩

theorem rho_zero (n : ℝ → ℝ) : rho n 0 = 0 := by simp [rho]

/-- Under Herglotz's condition, `turn < r` iff `p < ρ(r)`, for `0 ≤ p` and `r ∈ [0, R]`. -/
theorem turn_lt_iff {n : ℝ → ℝ} {R p r : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hp : 0 ≤ p) (hr : r ∈ Icc 0 R) :
    turn n R p < r ↔ p < rho n r := by
  set S := {r | r ∈ Icc 0 R ∧ rho n r ≤ p} with hS
  have hSeq : S = Icc 0 R ∩ rhoE n R ⁻¹' Iic p := by
    ext x; simp only [hS, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun h => ⟨h.1, (rhoE_eq h.1).symm ▸ h.2⟩, fun h => ⟨h.1, rhoE_eq h.1 ▸ h.2⟩⟩
  have hcl : IsClosed S := hSeq ▸ isClosed_Icc.inter (isClosed_Iic.preimage (rhoE_continuous hR hn))
  have hne : S.Nonempty := ⟨0, ⟨le_rfl, hR⟩, by rw [rho_zero]; exact hp⟩
  have hbdd : BddAbove S := ⟨R, fun x hx => hx.1.2⟩
  have hmem : turn n R p ∈ S := hcl.csSup_mem hne hbdd
  constructor
  · intro h; by_contra hle; push Not at hle
    exact absurd (le_csSup hbdd ⟨hr, hle⟩) (not_le.2 h)
  · intro h
    exact (hm.lt_iff_lt hmem.1 hr).1 (lt_of_le_of_lt hmem.2 h)

theorem turn_nonneg {n : ℝ → ℝ} {R p : ℝ} (hR : 0 ≤ R) (hp : 0 ≤ p) : 0 ≤ turn n R p :=
  le_csSup ⟨R, fun _ hx => hx.1.2⟩ ⟨⟨le_rfl, hR⟩, by rw [rho_zero]; exact hp⟩

/-! ## Herglotz–Wiechert inversion -/

/-- The region `s < p < ρ(R)`, `0 < r < R`, `p < ρ(r)` of the double integral. -/
def hwRegion (n : ℝ → ℝ) (R s : ℝ) : Set (ℝ × ℝ) :=
  {q | s < q.1} ∩ ({q | q.1 < rhoE n R R} ∩ ({q | 0 < q.2} ∩ ({q | q.2 < R} ∩
    {q | q.1 < rhoE n R q.2})))

/-- The double integrand: Abel weight times the angle integrand. -/
def hwK (n : ℝ → ℝ) (R s : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * q.1 / √(q.1 ^ 2 - s ^ 2) * (1 / (q.2 * √(rhoE n R q.2 ^ 2 - q.1 ^ 2))))

theorem hwRegion_measurable {n : ℝ → ℝ} {R : ℝ} (s : ℝ) (hc : Continuous (rhoE n R)) :
    MeasurableSet (hwRegion n R s) :=
  ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
    (isOpen_lt continuous_fst (hc.comp continuous_snd)))))).measurableSet

theorem hwK_measurable {n : ℝ → ℝ} {R : ℝ} (s : ℝ) (hc : Continuous (rhoE n R)) :
    Measurable (hwK n R s) := by
  have hm := hc.measurable
  unfold hwK
  apply ENNReal.measurable_ofReal.comp
  fun_prop

theorem mem_hwRegion {n : ℝ → ℝ} {R s p r : ℝ} :
    (p, r) ∈ hwRegion n R s ↔
      s < p ∧ p < rhoE n R R ∧ 0 < r ∧ r < R ∧ p < rhoE n R r := Iff.rfl

/-- **Herglotz–Wiechert.** Under Herglotz's condition (`ρ = r n` strictly increasing), the
angle data recover `r₀` from `ρ(r₀)`:
`log (R / r₀) = π⁻¹ ∫_{ρ(r₀)}^{ρ(R)} ΔΘ(p) / √(p² - ρ(r₀)²) dp`. -/
theorem herglotz_wiechert_inversion {n : ℝ → ℝ} {R r₀ : ℝ} (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hr₀ : r₀ ∈ Ioo 0 R) :
    Real.log (R / r₀) =
      π⁻¹ * ∫ p in Ioo (rho n r₀) (rho n R), rayAngle n R p / √(p ^ 2 - rho n r₀ ^ 2) := by
  obtain ⟨h0, h0R⟩ := hr₀
  have hR : 0 ≤ R := (h0.trans h0R).le
  have hRmem : R ∈ Icc 0 R := ⟨hR, le_rfl⟩
  have hr₀mem : r₀ ∈ Icc 0 R := ⟨h0.le, h0R.le⟩
  obtain ⟨s, hs⟩ : ∃ s, s = rho n r₀ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = rho n R := ⟨_, rfl⟩
  rw [← hs, ← hP]
  have hs0 : 0 < s := by
    have := hm ⟨le_rfl, hR⟩ hr₀mem h0; rwa [rho_zero, ← hs] at this
  have hc := rhoE_continuous hR hn
  have hER : rhoE n R R = P := by rw [rhoE_eq hRmem, hP]
  set F : ℝ × ℝ → ℝ≥0∞ := (hwRegion n R s).indicator (hwK n R s) with hF
  have hFm : Measurable F := (hwK_measurable s hc).indicator (hwRegion_measurable s hc)
  set L : ℝ → ℝ≥0∞ := fun p => ∫⁻ r, F (p, r) with hL
  have hLm : Measurable L := hFm.lintegral_prod_right'
  -- the slice of the region at `r`
  have hslice_r : ∀ r, (∫⁻ p, F (p, r)) =
      (Ioo r₀ R).indicator (fun r => ENNReal.ofReal (π / r)) r := by
    intro r
    by_cases hr : r ∈ Ioo r₀ R
    · have hrI : r ∈ Icc 0 R := ⟨(h0.trans hr.1).le, hr.2.le⟩
      have hsu : s < rho n r := by rw [hs]; exact hm hr₀mem hrI hr.1
      rw [Set.indicator_of_mem hr]
      have hset : ∀ p, F (p, r) = (Ioo s (rho n r)).indicator
          (fun p => ENNReal.ofReal (2 * p / (√(p ^ 2 - s ^ 2) * √(rho n r ^ 2 - p ^ 2))) *
            ENNReal.ofReal (1 / r)) p := by
        intro p
        by_cases hp : p ∈ Ioo s (rho n r)
        · have hmem : (p, r) ∈ hwRegion n R s := by
            refine mem_hwRegion.2 ⟨hp.1, ?_, h0.trans hr.1, hr.2, ?_⟩
            · rw [hER, hP]; exact hp.2.trans (hm hrI hRmem hr.2)
            · rw [rhoE_eq hrI]; exact hp.2
          rw [hF, Set.indicator_of_mem hmem, Set.indicator_of_mem hp, hwK, rhoE_eq hrI,
            ← ENNReal.ofReal_mul (abel_kernel_nonneg hs0.le hp)]
          congr 1; ring
        · rw [Set.indicator_of_notMem hp, hF, Set.indicator_of_notMem]
          intro hmem
          obtain ⟨h1, -, -, -, h5⟩ := mem_hwRegion.1 hmem
          rw [rhoE_eq hrI] at h5
          exact hp ⟨h1, h5⟩
      simp_rw [hset]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        abel_kernel_lintegral hs0.le hsu, ← ENNReal.ofReal_mul pi_pos.le]
      congr 1; ring
    · rw [Set.indicator_of_notMem hr]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun p => ?_)
      change (hwRegion n R s).indicator (hwK n R s) (p, r) = 0
      rw [Set.indicator_of_notMem]
      intro hmem
      obtain ⟨h1, -, h3, h4, h5⟩ := mem_hwRegion.1 hmem
      have hrI : r ∈ Icc 0 R := ⟨h3.le, h4.le⟩
      rw [rhoE_eq hrI] at h5
      exact hr ⟨(hm.lt_iff_lt hr₀mem hrI).1 (hs ▸ h1.trans h5), h4⟩
  -- the total
  have htot : ∫⁻ p, L p = ENNReal.ofReal (π * Real.log (R / r₀)) := by
    rw [hL, lintegral_lintegral_swap (f := fun p r => F (p, r))
      (show AEMeasurable (Function.uncurry fun p r => F (p, r)) _ from hFm.aemeasurable)]
    simp_rw [hslice_r]
    rw [lintegral_indicator measurableSet_Ioo]
    have hcont : ContinuousOn (fun r : ℝ => π / r) (Icc r₀ R) :=
      continuousOn_const.div continuousOn_id fun x hx => (h0.trans_le hx.1).ne'
    have hint : IntegrableOn (fun r : ℝ => π / r) (Ioo r₀ R) :=
      hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx =>
        div_nonneg pi_pos.le (h0.trans hx.1).le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0R.le]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h0 (h0.trans h0R), div_eq_mul_inv]
  have hLsupp : Function.support L ⊆ Ioo s P := by
    intro p hp
    by_contra hpI
    apply hp
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun r => ?_)
    change (hwRegion n R s).indicator (hwK n R s) (p, r) = 0
    rw [Set.indicator_of_notMem]
    intro hmem
    obtain ⟨h1, h2, -, -, -⟩ := mem_hwRegion.1 hmem
    exact hpI ⟨h1, hER ▸ h2⟩
  have hfin : ∫⁻ p in Ioo s P, L p ≠ ⊤ := by
    rw [setLIntegral_eq_of_support_subset hLsupp, htot]; exact ENNReal.ofReal_ne_top
  -- the angle data as `L`
  have hangle : ∀ p ∈ Ioo s P, rayAngle n R p / √(p ^ 2 - s ^ 2) = (L p).toReal := by
    intro p hp
    have hp0 : 0 < p := hs0.trans hp.1
    have hturn : ∀ r, r ∈ Ioo (turn n R p) R ↔ (p, r) ∈ hwRegion n R s := by
      intro r
      rw [mem_hwRegion, hER]
      constructor
      · rintro ⟨h1, h2⟩
        have hr0 : 0 < r := (turn_nonneg hR hp0.le).trans_lt h1
        have hrI : r ∈ Icc 0 R := ⟨hr0.le, h2.le⟩
        exact ⟨hp.1, hp.2, hr0, h2,
          by rw [rhoE_eq hrI]; exact (turn_lt_iff hR hn hm hp0.le hrI).1 h1⟩
      · rintro ⟨-, -, h3, h4, h5⟩
        have hrI : r ∈ Icc 0 R := ⟨h3.le, h4.le⟩
        rw [rhoE_eq hrI] at h5
        exact ⟨(turn_lt_iff hR hn hm hp0.le hrI).2 h5, h4⟩
    have hw : 0 ≤ 2 * p / √(p ^ 2 - s ^ 2) := by positivity
    have hLp : L p = ENNReal.ofReal (2 * p / √(p ^ 2 - s ^ 2)) *
        ∫⁻ r in Ioo (turn n R p) R, ENNReal.ofReal (1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) := by
      rw [hL, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ Ioo (turn n R p) R
      · rw [hF, Set.indicator_of_mem ((hturn r).1 hr), Set.indicator_of_mem hr, hwK,
          ENNReal.ofReal_mul hw]
      · rw [hF, Set.indicator_of_notMem (fun h => hr ((hturn r).2 h)), Set.indicator_of_notMem hr]
    have hcongr : ∫ r in Ioo (turn n R p) R, 1 / (r * √(rho n r ^ 2 - p ^ 2)) =
        ∫ r in Ioo (turn n R p) R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hr0 : 0 < r := (turn_nonneg hR hp0.le).trans_lt hr.1
      rw [rhoE_eq ⟨hr0.le, hr.2.le⟩]
    have hnn : ∀ r ∈ Ioo (turn n R p) R, 0 ≤ 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) := fun r hr =>
      have hr0 : 0 < r := (turn_nonneg hR hp0.le).trans_lt hr.1
      by positivity
    have hmeas : Measurable fun r => 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
      have := hc.measurable; fun_prop
    rw [rayAngle, hcongr, integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hnn))
      hmeas.aestronglyMeasurable,
      hLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hangle,
    integral_toReal hLm.aemeasurable (ae_lt_top' hLm.aemeasurable.restrict hfin),
    setLIntegral_eq_of_support_subset hLsupp, htot,
    ENNReal.toReal_ofReal (mul_nonneg pi_pos.le (Real.log_nonneg ((one_le_div h0).2 h0R.le)))]
  field_simp

/-- **Uniqueness.** Under Herglotz's condition the angle data, with the boundary value `ρ(R)`,
determine the index `n` on `[0, R]`. -/
theorem rayAngle_determines_index {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hRR : rho n₁ R = rho n₂ R)
    (hdata : ∀ p ∈ Ioo 0 (rho n₁ R), rayAngle n₁ R p = rayAngle n₂ R p) :
    EqOn n₁ n₂ (Icc 0 R) := by
  have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have hIoo : EqOn n₁ n₂ (Ioc 0 R) := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with hrR | hrR
    · subst hrR
      have := hRR; unfold rho at this
      exact mul_left_cancel₀ hr.1.ne' this
    have hrI : r ∈ Icc 0 R := ⟨hr.1.le, hr.2⟩
    have hs0 : 0 < rho n₁ r := by
      have := hm₁ ⟨le_rfl, hR.le⟩ hrI hr.1; rwa [rho_zero] at this
    have hsP : rho n₁ r < rho n₁ R := hm₁ hrI hRmem hrR
    obtain ⟨r₂, hr₂I, hr₂⟩ : ∃ r₂ ∈ Icc 0 R, rho n₂ r₂ = rho n₁ r := by
      have hρ₂ : ContinuousOn (rho n₂) (Icc 0 R) := continuousOn_id.mul hn₂
      have := intermediate_value_Icc hR.le hρ₂
      rw [rho_zero] at this
      exact this ⟨hs0.le, hRR ▸ hsP.le⟩
    have hr₂0 : 0 < r₂ := by
      rcases eq_or_lt_of_le hr₂I.1 with h | h
      · rw [← h, rho_zero] at hr₂; exact absurd hr₂.symm hs0.ne'
      · exact h
    have hr₂R : r₂ < R := by
      rcases eq_or_lt_of_le hr₂I.2 with h | h
      · rw [h, ← hRR] at hr₂; exact absurd hr₂ hsP.ne'
      · exact h
    have e₁ := herglotz_wiechert_inversion hn₁ hm₁ ⟨hr.1, hrR⟩
    have e₂ := herglotz_wiechert_inversion hn₂ hm₂ ⟨hr₂0, hr₂R⟩
    rw [hr₂, ← hRR] at e₂
    have hint : ∫ p in Ioo (rho n₁ r) (rho n₁ R), rayAngle n₁ R p / √(p ^ 2 - rho n₁ r ^ 2) =
        ∫ p in Ioo (rho n₁ r) (rho n₁ R), rayAngle n₂ R p / √(p ^ 2 - rho n₁ r ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioo fun p hp => by rw [hdata p ⟨hs0.trans hp.1, hp.2⟩]
    have hlog : Real.log (R / r) = Real.log (R / r₂) := by rw [e₁, e₂, hint]
    have hdiv : R / r = R / r₂ :=
      Real.log_injOn_pos (div_pos hR hr.1) (div_pos hR hr₂0) hlog
    have hrr : r = r₂ := by
      rw [div_eq_div_iff hr.1.ne' hr₂0.ne'] at hdiv
      exact (mul_left_cancel₀ hR.ne' hdiv).symm
    rw [← hrr] at hr₂
    unfold rho at hr₂
    exact (mul_left_cancel₀ hr.1.ne' hr₂).symm
  refine hIoo.of_subset_closure hn₁ hn₂ Ioc_subset_Icc_self ?_
  rw [closure_Ioc hR.ne]

/-! ## A waveguide: without Herglotz's condition the data miss part of the medium -/

/-- A medium with a low-velocity layer in `1 < r < e`: `ρ = r` on `[0, 1]`,
`ρ = 1 + b(log r)` on `[1, e]`, `ρ = r / e` beyond. For `b ≥ 0` vanishing at `0` and `1`, rays
with `p ≥ 1` never enter the layer and rays with `p < 1` cross it. -/
def wgN (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ exp 1 then (1 + b (Real.log (max r 1))) / max r 1 else exp (-1)

/-- An asymmetric bump on `[0, 1]`. -/
def wgB₁ (t : ℝ) : ℝ := t * (1 - t) ^ 2

/-- Its mirror image in log-radius. -/
def wgB₂ (t : ℝ) : ℝ := wgB₁ (1 - t)

theorem one_lt_e : (1 : ℝ) < exp 1 := one_lt_exp_iff.2 one_pos

theorem e_lt_three : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)

theorem wgN_continuous {b : ℝ → ℝ} (hb : Continuous b) (hb1 : b 1 = 0) : Continuous (wgN b) := by
  have hmax : Continuous fun r : ℝ => max r 1 := continuous_id.max continuous_const
  have hpos : ∀ r : ℝ, max r 1 ≠ 0 := fun r => (lt_of_lt_of_le one_pos (le_max_right r 1)).ne'
  refine Continuous.if_le ?_ continuous_const continuous_id continuous_const ?_
  · exact (continuous_const.add (hb.comp (hmax.log hpos))).div hmax hpos
  · intro r hr
    rw [hr, max_eq_left one_lt_e.le, Real.log_exp, hb1, add_zero, Real.exp_neg, one_div]

theorem rho_wgN_le_one {b : ℝ → ℝ} (hb0 : b 0 = 0) {r : ℝ} (hr : r ≤ 1) : rho (wgN b) r = r := by
  unfold rho wgN
  rw [ite_eq_left (hr.trans one_lt_e.le), max_eq_right hr, Real.log_one, hb0]; ring

theorem rho_wgN_mid {b : ℝ → ℝ} {r : ℝ} (h1 : 1 ≤ r) (he : r ≤ exp 1) :
    rho (wgN b) r = 1 + b (Real.log r) := by
  unfold rho wgN
  rw [ite_eq_left he, max_eq_left h1]
  field_simp

theorem rho_wgN_gt {b : ℝ → ℝ} {r : ℝ} (he : exp 1 < r) : rho (wgN b) r = r * exp (-1) := by
  unfold rho wgN; rw [ite_eq_right (not_le.2 he)]

/-- The two media agree outside the layer. -/
theorem rho_wgN_eq_off {b c : ℝ → ℝ} (hb0 : b 0 = 0) (hb1 : b 1 = 0) (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    {r : ℝ} (hr : r ∉ Ioo 1 (exp 1)) : rho (wgN b) r = rho (wgN c) r := by
  rcases le_or_gt r 1 with h1 | h1
  · rw [rho_wgN_le_one hb0 h1, rho_wgN_le_one hc0 h1]
  have he : exp 1 ≤ r := by
    by_contra h; exact hr ⟨h1, not_le.1 h⟩
  rcases eq_or_lt_of_le he with h | h
  · rw [← h, rho_wgN_mid one_lt_e.le le_rfl, rho_wgN_mid one_lt_e.le le_rfl, Real.log_exp, hb1, hc1]
  · rw [rho_wgN_gt h, rho_wgN_gt h]

/-- Beyond `r = 1`, `ρ ≥ 1`. -/
theorem one_le_rho_wgN {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) {r : ℝ} (hr : 1 < r) :
    1 ≤ rho (wgN b) r := by
  rcases le_or_gt r (exp 1) with he | he
  · rw [rho_wgN_mid hr.le he]
    have hl0 : 0 ≤ Real.log r := Real.log_nonneg hr.le
    have hl1 : Real.log r ≤ 1 := (Real.log_le_log (by linarith) he).trans (Real.log_exp 1).le
    linarith [hb _ ⟨hl0, hl1⟩]
  · rw [rho_wgN_gt he, Real.exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos 1)]; exact he.le

theorem rho_wgN_e {b : ℝ → ℝ} (hb1 : b 1 = 0) : rho (wgN b) (exp 1) = 1 := by
  rw [rho_wgN_mid one_lt_e.le le_rfl, Real.log_exp, hb1, add_zero]

/-- Both media have the same outermost turning radius for every `p`. -/
theorem turn_wgN_eq {b c : ℝ → ℝ} (hb0 : b 0 = 0) (hb1 : b 1 = 0) (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ c t) (p : ℝ) :
    turn (wgN b) 3 p = turn (wgN c) 3 p := by
  unfold turn
  rcases lt_or_ge p 1 with hp | hp
  · congr 1
    ext r
    simp only [mem_ofPred_eq]
    by_cases hr : r ∈ Ioo 1 (exp 1)
    · exact ⟨fun h => absurd (h.2.trans_lt hp) (not_lt.2 (one_le_rho_wgN hb hr.1)),
        fun h => absurd (h.2.trans_lt hp) (not_lt.2 (one_le_rho_wgN hc hr.1))⟩
    · rw [rho_wgN_eq_off hb0 hb1 hc0 hc1 hr]
  · have key : ∀ d : ℝ → ℝ, d 1 = 0 → sSup {r | r ∈ Icc (0 : ℝ) 3 ∧ rho (wgN d) r ≤ p} =
        sSup ({r | r ∈ Icc (0 : ℝ) 3 ∧ rho (wgN d) r ≤ p} ∪ Icc 1 (exp 1)) := by
      intro d hd1
      have hemem : exp 1 ∈ {r | r ∈ Icc (0 : ℝ) 3 ∧ rho (wgN d) r ≤ p} :=
        ⟨⟨(exp_pos 1).le, e_lt_three.le⟩, by rw [rho_wgN_e hd1]; exact hp⟩
      have hbdd : BddAbove {r | r ∈ Icc (0 : ℝ) 3 ∧ rho (wgN d) r ≤ p} := ⟨3, fun x hx => hx.1.2⟩
      rw [csSup_union hbdd ⟨_, hemem⟩ bddAbove_Icc (nonempty_Icc.2 one_lt_e.le),
        csSup_Icc one_lt_e.le,
        sup_eq_left.2 (le_csSup hbdd hemem)]
    rw [key b hb1, key c hc1]
    congr 1
    ext r
    simp only [mem_union, mem_ofPred_eq]
    by_cases hr : r ∈ Icc 1 (exp 1)
    · simp [hr]
    · have : r ∉ Ioo 1 (exp 1) := fun h => hr (Ioo_subset_Icc_self h)
      rw [rho_wgN_eq_off hb0 hb1 hc0 hc1 this]

theorem turn_wgN_nonneg (b : ℝ → ℝ) (p : ℝ) : 0 ≤ turn (wgN b) 3 p :=
  Real.sSup_nonneg fun _ hx => hx.1.1

/-- Either the rays cross the whole layer (`turn ≤ 1`) or they miss it (`e ≤ turn`). -/
theorem turn_wgN_cases {b : ℝ → ℝ} (hb1 : b 1 = 0) (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (p : ℝ) :
    turn (wgN b) 3 p ≤ 1 ∨ exp 1 ≤ turn (wgN b) 3 p := by
  unfold turn
  rcases lt_or_ge p 1 with hp | hp
  · left
    refine Real.sSup_le (fun r hr => ?_) zero_le_one
    by_contra h
    exact absurd (hr.2.trans_lt hp) (not_lt.2 (one_le_rho_wgN hb (not_le.1 h)))
  · right
    exact le_csSup ⟨3, fun x hx => hx.1.2⟩
      ⟨⟨(exp_pos 1).le, e_lt_three.le⟩, by rw [rho_wgN_e hb1]; exact hp⟩

/-- `r = e^t` on the layer. -/
theorem lintegral_layer_exp (g : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioo 1 (exp 1), g (Real.log r) * ENNReal.ofReal (1 / r) = ∫⁻ t in Ioo 0 1, g t := by
  have himg : exp '' Ioo 0 1 = Ioo 1 (exp 1) := by
    ext r
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨one_lt_exp_iff.2 h0, exp_lt_exp.2 h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨Real.log r, ⟨Real.log_pos h0, (Real.log_lt_log (one_pos.trans h0) h1).trans_eq
        (Real.log_exp 1)⟩, Real.exp_log (one_pos.trans h0)⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [Real.log_exp, abs_of_pos (exp_pos t), mul_comm, mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),
    one_div, inv_mul_cancel₀ (exp_pos t).ne', ENNReal.ofReal_one, mul_one]

/-- The reflection `t ↦ 1 - t` of the layer. -/
theorem lintegral_layer_reflect (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo 0 1, g (1 - t) = ∫⁻ t in Ioo 0 1, g t := by
  have himg : (fun t : ℝ => 1 - t) '' Ioo 0 1 = Ioo 0 1 := by
    ext r
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩; exact ⟨1 - r, ⟨by linarith, by linarith⟩, by ring⟩
  conv_rhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f := fun t : ℝ => 1 - t) (f' := fun _ => -1)
    measurableSet_Ioo (fun x _ => ((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt)
    (sub_right_injective.injOn)]
  simp

/-- The ray integrals of the two mirror media agree, for any nonnegative `h(ρ)`. -/
theorem wg_integral_eq {b c : ℝ → ℝ} (hbc : Continuous b) (hb0 : b 0 = 0) (hb1 : b 1 = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (hcb : ∀ t, c t = b (1 - t)) (h : ℝ → ℝ) (hh : Measurable h)
    (hh0 : ∀ x, 0 ≤ h x) (p : ℝ) :
    ∫ r in Ioo (turn (wgN b) 3 p) 3, h (rho (wgN b) r) / r =
      ∫ r in Ioo (turn (wgN c) 3 p) 3, h (rho (wgN c) r) / r := by
  have hcdef : c = fun t => b (1 - t) := funext hcb
  have hc0 : c 0 = 0 := by simp [hcdef, hb1]
  have hc1 : c 1 = 0 := by simp [hcdef, hb0]
  have hcc : Continuous c := hcdef ▸ hbc.comp (continuous_const.sub continuous_id)
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ c t := fun t ht => by
    rw [hcb]; exact hb _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← turn_wgN_eq hb0 hb1 hc0 hc1 hb hc p]
  obtain ⟨T, hT⟩ : ∃ T, T = turn (wgN b) 3 p := ⟨_, rfl⟩
  rw [← hT]
  have hT0 : 0 ≤ T := hT ▸ turn_wgN_nonneg b p
  have hTc : T ≤ 1 ∨ exp 1 ≤ T := hT ▸ turn_wgN_cases hb1 hb p
  have toL : ∀ d : ℝ → ℝ, Continuous d → d 1 = 0 → ∫ r in Ioo T 3, h (rho (wgN d) r) / r =
      (∫⁻ r in Ioo T 3, ENNReal.ofReal (h (rho (wgN d) r) / r)).toReal := by
    intro d hd hd1
    have hρ : Measurable (rho (wgN d)) := (continuous_id.mul (wgN_continuous hd hd1)).measurable
    have hm : Measurable fun r => h (rho (wgN d) r) / r := (hh.comp hρ).div measurable_id
    exact integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun r hr => div_nonneg (hh0 _) (hT0.trans hr.1.le)))
      hm.aestronglyMeasurable
  rw [toL b hbc hb1, toL c hcc hc1]
  congr 1
  rw [← lintegral_inter_add_sdiff _ (Ioo T 3) (measurableSet_Ioo : MeasurableSet (Ioo 1 (exp 1))),
    ← lintegral_inter_add_sdiff _ (Ioo T 3) (measurableSet_Ioo : MeasurableSet (Ioo 1 (exp 1)))]
  congr 1
  · rcases hTc with hT1 | hTe
    · have hI : Ioo T 3 ∩ Ioo 1 (exp 1) = Ioo 1 (exp 1) :=
        inter_eq_right.2 (Ioo_subset_Ioo hT1 e_lt_three.le)
      rw [hI]
      have hlayer : ∀ d : ℝ → ℝ, ∫⁻ r in Ioo 1 (exp 1), ENNReal.ofReal (h (rho (wgN d) r) / r) =
          ∫⁻ t in Ioo 0 1, ENNReal.ofReal (h (1 + d t)) := by
        intro d
        rw [← lintegral_layer_exp]
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        rw [rho_wgN_mid hr.1.le hr.2.le, ← ENNReal.ofReal_mul (hh0 _), div_eq_mul_one_div]
      rw [hlayer b, hlayer c, hcdef]
      exact (lintegral_layer_reflect fun t => ENNReal.ofReal (h (1 + b t))).symm
    · have hI : Ioo T 3 ∩ Ioo 1 (exp 1) = ∅ :=
        eq_empty_iff_forall_notMem.2 fun r hr => by linarith [hr.1.1, hr.2.2]
      rw [hI, Measure.restrict_empty, lintegral_zero_measure, lintegral_zero_measure]
  · refine setLIntegral_congr_fun (measurableSet_Ioo.diff measurableSet_Ioo) fun r hr => ?_
    rw [rho_wgN_eq_off hb0 hb1 hc0 hc1 hr.2]

theorem wgB₁_continuous : Continuous wgB₁ := by unfold wgB₁; fun_prop

theorem wgB₁_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ wgB₁ t := fun t ht => by
  unfold wgB₁; exact mul_nonneg ht.1 (sq_nonneg _)

theorem wgN_pos {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (r : ℝ) : 0 < wgN b r := by
  unfold wgN
  split_ifs with he
  · have h1 : 1 ≤ max r 1 := le_max_right r 1
    have hl0 : 0 ≤ Real.log (max r 1) := Real.log_nonneg h1
    have hl1 : Real.log (max r 1) ≤ 1 :=
      (Real.log_le_log (by linarith) (max_le he one_lt_e.le)).trans (Real.log_exp 1).le
    have := hb _ ⟨hl0, hl1⟩
    positivity
  · exact exp_pos _

/-- **Waveguide blind zone** (after Gerver–Markushevich 1966). Two different continuous
positive media on the ball of radius `3`, with the same boundary value `ρ(3)`, have the same angle
and time ray integrals for every ray parameter `p`. The second is the first with its low-velocity
layer reflected in log-radius. -/
theorem waveguide_blind_zone :
    Continuous (wgN wgB₁) ∧ Continuous (wgN wgB₂) ∧ (∀ r, 0 < wgN wgB₁ r) ∧ (∀ r, 0 < wgN wgB₂ r) ∧
      wgN wgB₁ (exp (1 / 4)) ≠ wgN wgB₂ (exp (1 / 4)) ∧ rho (wgN wgB₁) 3 = rho (wgN wgB₂) 3 ∧
      ∀ p, rayAngle (wgN wgB₁) 3 p = rayAngle (wgN wgB₂) 3 p ∧
        rayTime (wgN wgB₁) 3 p = rayTime (wgN wgB₂) 3 p := by
  have hb0 : wgB₁ 0 = 0 := by simp [wgB₁]
  have hb1 : wgB₁ 1 = 0 := by simp [wgB₁]
  have hc0 : wgB₂ 0 = 0 := by simp [wgB₂, wgB₁]
  have hc1 : wgB₂ 1 = 0 := by simp [wgB₂, wgB₁]
  have hcc : Continuous wgB₂ := wgB₁_continuous.comp (continuous_const.sub continuous_id)
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ wgB₂ t := fun t ht =>
    wgB₁_nonneg _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hq : exp (1 / 4) ≤ exp 1 := exp_le_exp.2 (by norm_num)
  have hq1 : 1 ≤ exp (1 / 4) := one_le_exp (by norm_num)
  refine ⟨wgN_continuous wgB₁_continuous hb1, wgN_continuous hcc hc1, wgN_pos wgB₁_nonneg,
    wgN_pos hc, ?_, ?_, fun p => ⟨?_, ?_⟩⟩
  · unfold wgN
    rw [ite_eq_left hq, ite_eq_left hq, max_eq_left hq1, Real.log_exp]
    intro h
    have hpos : (0 : ℝ) < exp (1 / 4) := exp_pos _
    rw [div_left_inj₀ hpos.ne'] at h
    simp only [wgB₂, wgB₁] at h
    norm_num at h
  · rw [rho_wgN_gt e_lt_three, rho_wgN_gt e_lt_three]
  · unfold rayAngle
    congr 1
    have e := wg_integral_eq wgB₁_continuous hb0 hb1 wgB₁_nonneg (c := wgB₂) (fun _ => rfl)
      (fun x => 1 / √(x ^ 2 - p ^ 2)) (by fun_prop) (fun x => by positivity) p
    convert e using 2 <;> (ext r; ring)
  · unfold rayTime
    congr 1
    have e := wg_integral_eq wgB₁_continuous hb0 hb1 wgB₁_nonneg (c := wgB₂) (fun _ => rfl)
      (fun x => x ^ 2 / √(x ^ 2 - p ^ 2)) (by fun_prop) (fun x => by positivity) p
    convert e using 2 <;> (ext r; ring)

/-- Herglotz's condition cannot be dropped from `rayAngle_determines_index`. -/
theorem herglotz_condition_needed :
    ¬ ∀ n₁ n₂ : ℝ → ℝ, ContinuousOn n₁ (Icc 0 3) → ContinuousOn n₂ (Icc 0 3) →
      rho n₁ 3 = rho n₂ 3 → (∀ p ∈ Ioo 0 (rho n₁ 3), rayAngle n₁ 3 p = rayAngle n₂ 3 p) →
      EqOn n₁ n₂ (Icc 0 3) := by
  intro h
  obtain ⟨c₁, c₂, -, -, hne, hR, hdata⟩ := waveguide_blind_zone
  exact hne (h _ _ c₁.continuousOn c₂.continuousOn hR (fun p _ => (hdata p).1)
    ⟨(exp_pos _).le, (exp_le_exp.2 (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans e_lt_three.le⟩)

end MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
