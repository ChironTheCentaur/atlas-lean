/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Mixed norms `L^p_{e₃} L^q_{e₁₂}` and box Bernstein (Haberman's Lemma lpchia, tooling)

Haberman, arXiv 1512.01580, proof of Lemma lpchia (H:l.824-901): the low-modulation `λ > μ`
term is bounded by Bernstein in the `e₁, e₂` directions into `L²_{e₃}L^{1/(1−σ/2)}_{e₁₂}`, then
a mixed Hölder inequality.

* `sliceP p g x`: the `L^p` mass of `g` on the plane `x + span(e₁, e₂)`; `mixLpq`, `mixLinf`:
  the mixed norms (`mixLpq_self_eLpNorm`: `L^p_{e₃}L^p_{e₁₂} = L^p`, Fubini through the slices).
* `planeConv K f`: convolution along the plane; `scaleK μ l k₁ k₂` the box kernel
  (`fourier_planeConv_scaleK`: the multiplier `𝓕k₁(ξ·e₁/μ) 𝓕k₂(ξ·e₂/l)`).
* `box_bernstein` (T1): `‖B_{μ,l}(A·G)‖₂ ≤ C (μl)^{1/2−σ/2} ‖A‖_{L^∞L²} ‖G‖_{L²L^{2/(1−σ)}}`,
  `boxConst_schwartz_ne_top`; frame versions `box_bernstein_frame`, `fourier_planeConvF_scaleK`.

The slice mass, the plane embedding and the pointwise plane Hölder bound are from the A2 kill test
(`a2/LpchiaKill_scratch.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanMixedNorm3D


abbrev R3 := EuclideanSpace ℝ (Fin 3)
def ev (i : Fin 3) : R3 := EuclideanSpace.single i 1
/-- plane embedding `(s,t) ↦ s e₁ + t e₂`. -/
def pl (y : ℝ × ℝ) : R3 := y.1 • ev 0 + y.2 • ev 1
/-- height `h e₃`. -/
def hgt (h : ℝ) : R3 := h • ev 2

theorem pl_sub (y y' : ℝ × ℝ) : pl (y - y') = pl y - pl y' := by
  simp only [pl, Prod.fst_sub, Prod.snd_sub, sub_smul]; abel

theorem pl_add (y y' : ℝ × ℝ) : pl (y + y') = pl y + pl y' := by
  simp only [pl, Prod.fst_add, Prod.snd_add, add_smul]; abel

theorem measurable_pl : Measurable pl := by unfold pl; fun_prop

/-- `x ↦ (x₂, (-x₀, -x₁))`. -/
def psiC (x : R3) : ℝ × (ℝ × ℝ) := (x 2, (-(x 0), -(x 1)))

theorem measurePreserving_psiC : MeasurePreserving psiC := by
  have h1 := (PiLp.volume_preserving_ofLp (ι := Fin 3))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h4 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ)))
  have := h4.comp (h3.comp (h2.comp h1))
  convert this using 1
  funext x
  simp only [psiC, MeasurableEquiv.finTwoArrow_apply, Fin.isValue, Nat.reduceAdd,
    MeasurableEquiv.piFinSuccAbove_apply, Function.comp_apply, Fin.insertNthEquiv_symm_apply,
    Prod.map_apply, id_eq, Prod.neg_mk]
  rfl

theorem hgt_sub_pl_psiC (x : R3) : hgt (psiC x).1 - pl (psiC x).2 = x := by
  ext i; fin_cases i <;> simp [hgt, pl, ev, psiC]

/-- **Fubini through the slices**: `∫ F = ∫_h ∫_{ℝ²} F(h e₃ − pl y)`. -/
theorem lintegral_eq_slices {F : R3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ h, ∫⁻ y, F (hgt h - pl y) := by
  have hΦ : Measurable (fun q : ℝ × (ℝ × ℝ) => hgt q.1 - pl q.2) := by
    unfold hgt; exact (measurable_fst.smul_const _).sub (measurable_pl.comp measurable_snd)
  calc ∫⁻ x, F x = ∫⁻ x, (F ∘ fun q : ℝ × (ℝ × ℝ) => hgt q.1 - pl q.2) (psiC x) := by
        simp only [Function.comp_apply, hgt_sub_pl_psiC]
    _ = ∫⁻ q, (F ∘ fun q : ℝ × (ℝ × ℝ) => hgt q.1 - pl q.2) q
          ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
        measurePreserving_psiC.lintegral_comp (hF.comp hΦ)
    _ = _ := lintegral_prod _ (hF.comp hΦ).aemeasurable

variable {E : Type*} [NormedAddCommGroup E]

/-- slice `L^p` mass of `g` through the plane `x + span(e₁,e₂)`. -/
def sliceP (p : ℝ) (g : R3 → E) (x : R3) : ℝ≥0∞ := ∫⁻ y, ‖g (x - pl y)‖ₑ ^ p

theorem sliceP_add_pl (p : ℝ) (g : R3 → E) (x : R3) (y0 : ℝ × ℝ) :
    sliceP p g (x + pl y0) = sliceP p g x := by
  unfold sliceP
  have : ∀ y, x + pl y0 - pl y = x - pl (y - y0) := by
    intro y; rw [pl_sub]; abel
  simp_rw [this]
  exact lintegral_sub_right_eq_self (fun y => ‖g (x - pl y)‖ₑ ^ p) y0

theorem sliceP_sub_pl (p : ℝ) (g : R3 → E) (x : R3) (y0 : ℝ × ℝ) :
    sliceP p g (x - pl y0) = sliceP p g x := by
  rw [sub_eq_add_neg, ← show pl (-y0) = -pl y0 by simp [pl]; abel, sliceP_add_pl]

/-- mixed norm `L^p_{e₃} L^q_{e₁₂}`. -/
def mixLpq (p q : ℝ) (g : R3 → E) : ℝ≥0∞ := (∫⁻ h, sliceP q g (hgt h) ^ (p / q)) ^ (1 / p)

/-- mixed norm `L^∞_{e₃} L^q_{e₁₂}` (sup over heights). -/
def mixLinf (q : ℝ) (g : R3 → E) : ℝ≥0∞ := ⨆ h, sliceP q g (hgt h) ^ (1 / q)

/-- **M1a**: `L^p_{e₃}L^p_{e₁₂} = L^p`. -/
theorem mixLpq_self {p : ℝ} (hp : 0 < p) {g : R3 → E} (hg : Measurable fun x => ‖g x‖ₑ) :
    mixLpq p p g = (∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p) := by
  unfold mixLpq sliceP
  rw [div_self hp.ne', lintegral_eq_slices (hg.pow_const p)]
  simp

theorem mixLpq_self_eLpNorm {p : ℝ} (hp : 0 < p) {g : R3 → E} (hg : Measurable fun x => ‖g x‖ₑ)
    (hgs : AEStronglyMeasurable g volume) :
    mixLpq p p g = eLpNorm g (ENNReal.ofReal p) volume := by
  rw [mixLpq_self hp hg, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp)
    ENNReal.ofReal_ne_top hgs,
    ENNReal.toReal_ofReal hp.le]


/-! ## Slice Hölder -/

/-- **M1b (slices)**: `‖H‖_{L^p(slice)} ≤ ‖A‖_{L^q(slice)}‖G‖_{L^r(slice)}` for `|H| ≤ |A||G|`,
`1/p = 1/q + 1/r`. -/
theorem sliceP_rpow_le_mul {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {p q r : ℝ} (hpqr : Real.HolderTriple q r p) {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) (x : R3) :
    sliceP p H x ^ (1 / p) ≤ sliceP q A x ^ (1 / q) * sliceP r G x ^ (1 / r) := by
  have hp := hpqr.pos'
  have hsh : Measurable fun y : ℝ × ℝ => x - pl y := measurable_const.sub measurable_pl
  unfold sliceP
  calc (∫⁻ y, ‖H (x - pl y)‖ₑ ^ p) ^ (1 / p)
      ≤ (∫⁻ y, ((fun y => ‖A (x - pl y)‖ₑ) * (fun y => ‖G (x - pl y)‖ₑ)) y ^ p) ^ (1 / p) := by
        gcongr with y; exact hHAG _
    _ ≤ _ := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hpqr volume (hA.comp hsh).aemeasurable
          (hG.comp hsh).aemeasurable


/-! ## Plane convolutions -/

/-- plane convolution `(K ⋆ f)(x) = ∫ K(y) f(x − pl y) dy`. -/
def planeConv (K : ℝ × ℝ → ℂ) (f : R3 → ℂ) (x : R3) : ℂ := ∫ y, K y * f (x - pl y)

/-- pointwise bound by the slice mass (A2's kill test, moved here). -/
theorem enorm_planeConv_le {p q : ℝ} (hpq : p.HolderConjugate q) {K : ℝ × ℝ → ℂ} {f : R3 → ℂ}
    (hK : Measurable fun y => ‖K y‖ₑ) (hf : Measurable fun x => ‖f x‖ₑ) (x : R3) :
    ‖planeConv K f x‖ₑ ≤ (∫⁻ y, ‖K y‖ₑ ^ q) ^ (1 / q) * sliceP p f x ^ (1 / p) := by
  have hm : AEMeasurable (fun y : ℝ × ℝ => ‖f (x - pl y)‖ₑ) :=
    (hf.comp (measurable_const.sub measurable_pl)).aemeasurable
  calc ‖planeConv K f x‖ₑ ≤ ∫⁻ y, ‖K y * f (x - pl y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y, ‖K y‖ₑ * ‖f (x - pl y)‖ₑ := by simp_rw [eNorm_mul]
    _ ≤ (∫⁻ y, ‖K y‖ₑ ^ q) ^ (1 / q) * (∫⁻ y, ‖f (x - pl y)‖ₑ ^ p) ^ (1 / p) := by
        have := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm hK.aemeasurable hm
        simpa using this
    _ = _ := rfl

/-- the same bound at every point of the slice through `x`. -/
theorem enorm_planeConv_sub_le {p q : ℝ} (hpq : p.HolderConjugate q) {K : ℝ × ℝ → ℂ}
    {f : R3 → ℂ} (hK : Measurable fun y => ‖K y‖ₑ) (hf : Measurable fun x => ‖f x‖ₑ)
    (x : R3) (z : ℝ × ℝ) :
    ‖planeConv K f (x - pl z)‖ₑ ≤ (∫⁻ y, ‖K y‖ₑ ^ q) ^ (1 / q) * sliceP p f x ^ (1 / p) := by
  rw [← sliceP_sub_pl p f x z]; exact enorm_planeConv_le hpq hK hf _

/-- `∫|K||f| ≤ ‖K‖₁^{1/q} (∫|K||f|^p)^{1/p}`. -/
theorem lintegral_mul_le_weighted {p q : ℝ} (hpq : p.HolderConjugate q) {k u : ℝ × ℝ → ℝ≥0∞}
    (hk : Measurable k) (hu : Measurable u) :
    ∫⁻ y, k y * u y ≤ (∫⁻ y, k y) ^ (1 / q) * (∫⁻ y, k y * u y ^ p) ^ (1 / p) := by
  have hp := hpq.pos; have hq := hpq.symm.pos
  have hsplit : ∀ y, k y * u y = (k y ^ (1 / q)) * (k y ^ (1 / p) * u y) := by
    intro y
    have he : 1 / q + 1 / p = 1 := by rw [add_comm]; simpa [one_div] using hpq.inv_add_inv_eq_one
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), he,
      ENNReal.rpow_one]
  calc ∫⁻ y, k y * u y = ∫⁻ y, ((fun y => k y ^ (1 / q)) * (fun y => k y ^ (1 / p) * u y)) y := by
        simp_rw [Pi.mul_apply, hsplit]
    _ ≤ (∫⁻ y, (k y ^ (1 / q)) ^ q) ^ (1 / q) * (∫⁻ y, (k y ^ (1 / p) * u y) ^ p) ^ (1 / p) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm (hk.pow_const _).aemeasurable
          ((hk.pow_const _).mul hu).aemeasurable
    _ = _ := by
        congr 2
        · congr 1; funext y; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
        · congr 1; funext y
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
            ENNReal.rpow_one]


/-- **Minkowski on slices**: `‖K ⋆ f‖_{L^p(slice)}^p ≤ ‖K‖₁^p ‖f‖_{L^p(slice)}^p`. -/
theorem sliceP_planeConv_le {p q : ℝ} (hpq : p.HolderConjugate q) {K : ℝ × ℝ → ℂ} {f : R3 → ℂ}
    (hK : Measurable fun y => ‖K y‖ₑ) (hf : Measurable fun x => ‖f x‖ₑ) (x : R3) :
    sliceP p (planeConv K f) x ≤ (∫⁻ y, ‖K y‖ₑ) ^ p * sliceP p f x := by
  have hp := hpq.pos; have hq := hpq.symm.pos
  set K1 := ∫⁻ y, ‖K y‖ₑ
  have hmeas2 : Measurable fun zy : (ℝ × ℝ) × (ℝ × ℝ) =>
      ‖K zy.2‖ₑ * ‖f (x - pl zy.1 - pl zy.2)‖ₑ ^ p :=
    (hK.comp measurable_snd).mul ((hf.comp ((measurable_const.sub
      (measurable_pl.comp measurable_fst)).sub (measurable_pl.comp measurable_snd))).pow_const p)
  have hpt : ∀ z, ‖planeConv K f (x - pl z)‖ₑ ^ p ≤
      K1 ^ (p / q) * ∫⁻ y, ‖K y‖ₑ * ‖f (x - pl z - pl y)‖ₑ ^ p := by
    intro z
    have h1 : ‖planeConv K f (x - pl z)‖ₑ ≤ ∫⁻ y, ‖K y‖ₑ * ‖f (x - pl z - pl y)‖ₑ := by
      unfold planeConv
      calc _ ≤ ∫⁻ y, ‖K y * f (x - pl z - pl y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ = _ := by simp_rw [eNorm_mul]
    have h2 := lintegral_mul_le_weighted hpq hK
      (hf.comp (measurable_const.sub measurable_pl) : Measurable fun y => ‖f (x - pl z - pl y)‖ₑ)
    calc ‖planeConv K f (x - pl z)‖ₑ ^ p
        ≤ (K1 ^ (1 / q) * (∫⁻ y, ‖K y‖ₑ * ‖f (x - pl z - pl y)‖ₑ ^ p) ^ (1 / p)) ^ p := by
          gcongr; exact h1.trans h2
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp.ne', ENNReal.rpow_one, one_div_mul_eq_div]
  have hin : ∀ y, ∫⁻ z, ‖f (x - pl z - pl y)‖ₑ ^ p = sliceP p f x := by
    intro y
    have : ∀ z, x - pl z - pl y = (x - pl y) - pl z := fun z => by abel
    simp_rw [this]
    exact sliceP_sub_pl p f x y
  calc sliceP p (planeConv K f) x = ∫⁻ z, ‖planeConv K f (x - pl z)‖ₑ ^ p := rfl
    _ ≤ ∫⁻ z, K1 ^ (p / q) * ∫⁻ y, ‖K y‖ₑ * ‖f (x - pl z - pl y)‖ₑ ^ p := lintegral_mono hpt
    _ = K1 ^ (p / q) * ∫⁻ z, ∫⁻ y, ‖K y‖ₑ * ‖f (x - pl z - pl y)‖ₑ ^ p :=
        lintegral_const_mul _ hmeas2.lintegral_prod_right'
    _ = K1 ^ (p / q) * ∫⁻ y, ∫⁻ z, ‖K y‖ₑ * ‖f (x - pl z - pl y)‖ₑ ^ p := by
        rw [lintegral_lintegral_swap hmeas2.aemeasurable]
    _ = K1 ^ (p / q) * ∫⁻ y, ‖K y‖ₑ * sliceP p f x := by
        congr 1; refine lintegral_congr fun y => ?_
        have hmz : Measurable fun z : ℝ × ℝ => ‖f (x - pl z - pl y)‖ₑ ^ p :=
          (hf.comp ((measurable_const.sub measurable_pl).sub measurable_const)).pow_const p
        rw [lintegral_const_mul _ hmz, hin]
    _ = K1 ^ (p / q) * (K1 * sliceP p f x) := by rw [lintegral_mul_const _ hK]
    _ = K1 ^ p * sliceP p f x := by
        have he : p / q + 1 = p := by
          have := hpq.inv_add_inv_eq_one; field_simp at this ⊢; linarith
        rw [← mul_assoc]; congr 1
        calc K1 ^ (p / q) * K1 = K1 ^ (p / q) * K1 ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
          _ = K1 ^ p := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (div_pos hp hq).le zero_le_one, he]


theorem measurable_planeConv {K : ℝ × ℝ → ℂ} {f : R3 → ℂ} (hK : Measurable K) (hf : Measurable f) :
    Measurable (planeConv K f) := by
  have : Measurable fun q : R3 × (ℝ × ℝ) => K q.2 * f (q.1 - pl q.2) :=
    (hK.comp measurable_snd).mul (hf.comp (measurable_fst.sub (measurable_pl.comp measurable_snd)))
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- **plane Bernstein on slices** (`L^p → L²`): `‖K ⋆ f‖²_{L²(slice)} ≤
‖K‖_q^{2−p}‖K‖₁^p ‖f‖²_{L^p(slice)}`, `1 < p ≤ 2`, `1/p + 1/q = 1`. -/
theorem sliceP_two_planeConv_le {p q : ℝ} (hpq : p.HolderConjugate q) (hp2 : p ≤ 2)
    {K : ℝ × ℝ → ℂ} {f : R3 → ℂ} (hK : Measurable K) (hf : Measurable f) (x : R3) :
    sliceP 2 (planeConv K f) x ≤
      ((∫⁻ y, ‖K y‖ₑ ^ q) ^ (1 / q)) ^ (2 - p) * (∫⁻ y, ‖K y‖ₑ) ^ p *
        (sliceP p f x ^ (1 / p)) ^ (2 : ℝ) := by
  have hp := hpq.pos
  have hKe : Measurable fun y => ‖K y‖ₑ := hK.eNorm
  have hfe : Measurable fun x => ‖f x‖ₑ := hf.eNorm
  set Kq := (∫⁻ y, ‖K y‖ₑ ^ q) ^ (1 / q)
  set K1 := ∫⁻ y, ‖K y‖ₑ
  set S := sliceP p f x ^ (1 / p)
  have hSp : sliceP p f x = S ^ p := by
    simp only [S]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hc : Measurable fun z : ℝ × ℝ => ‖planeConv K f (x - pl z)‖ₑ ^ p :=
    ((measurable_planeConv hK hf).eNorm.comp (measurable_const.sub measurable_pl)).pow_const p
  have hpt : ∀ z, ‖planeConv K f (x - pl z)‖ₑ ^ (2 : ℝ) ≤
      (Kq * S) ^ (2 - p) * ‖planeConv K f (x - pl z)‖ₑ ^ p := by
    intro z
    calc ‖planeConv K f (x - pl z)‖ₑ ^ (2 : ℝ)
        = ‖planeConv K f (x - pl z)‖ₑ ^ (2 - p) * ‖planeConv K f (x - pl z)‖ₑ ^ p := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hp.le]; norm_num
      _ ≤ _ := by gcongr; exact enorm_planeConv_sub_le hpq hKe hfe x z
  calc sliceP 2 (planeConv K f) x = ∫⁻ z, ‖planeConv K f (x - pl z)‖ₑ ^ (2 : ℝ) := rfl
    _ ≤ ∫⁻ z, (Kq * S) ^ (2 - p) * ‖planeConv K f (x - pl z)‖ₑ ^ p := lintegral_mono hpt
    _ = (Kq * S) ^ (2 - p) * sliceP p (planeConv K f) x := lintegral_const_mul _ hc
    _ ≤ (Kq * S) ^ (2 - p) * (K1 ^ p * S ^ p) := by
        gcongr; rw [← hSp]; exact sliceP_planeConv_le hpq hKe hfe x
    _ = Kq ^ (2 - p) * K1 ^ p * S ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
        have : S ^ (2 : ℝ) = S ^ (2 - p) * S ^ p := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hp.le]; norm_num
        rw [this]; ring


theorem measurable_sliceP_hgt {E₂ : Type*} [NormedAddCommGroup E₂] {r : ℝ} {G : R3 → E₂}
    (hG : Measurable fun x => ‖G x‖ₑ) : Measurable fun h : ℝ => sliceP r G (hgt h) := by
  have : Measurable fun q : ℝ × (ℝ × ℝ) => ‖G (hgt q.1 - pl q.2)‖ₑ ^ r :=
    (hG.comp ((measurable_fst.smul_const _).sub (measurable_pl.comp measurable_snd))).pow_const r
  exact this.lintegral_prod_right'

theorem sliceP_le_mixLinf {E₁ : Type*} [NormedAddCommGroup E₁] {q : ℝ} (hq : 0 < q)
    (A : R3 → E₁) (h : ℝ) : sliceP q A (hgt h) ≤ mixLinf q A ^ q := by
  calc sliceP q A (hgt h) = (sliceP q A (hgt h) ^ (1 / q)) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
    _ ≤ _ := by gcongr; exact le_iSup (fun h => sliceP q A (hgt h) ^ (1 / q)) h

/-- **T1, general form (box Bernstein + mixed Hölder)**: for a plane convolution `K ⋆ H` with
`|H| ≤ |A||G|`, `1 < p ≤ 2`, `1/p + 1/q = 1`, `1/p = 1/2 + 1/r`:
`‖K ⋆ H‖₂ ≤ (‖K‖_q^{2−p}‖K‖₁^p)^{1/2} ‖A‖_{L^∞_{e₃}L²_{e₁₂}} ‖G‖_{L²_{e₃}L^r_{e₁₂}}`. -/
theorem lintegral_planeConv_le_mix {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {p q r : ℝ} (hpq : p.HolderConjugate q) (hp2 : p ≤ 2) (hpr : Real.HolderTriple 2 r p)
    {K : ℝ × ℝ → ℂ} {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hK : Measurable K) (hH : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) :
    (∫⁻ x, ‖planeConv K H x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (((∫⁻ y, ‖K y‖ₑ ^ q) ^ (1 / q)) ^ (2 - p) * (∫⁻ y, ‖K y‖ₑ) ^ p) ^ (1 / 2 : ℝ) *
        mixLinf 2 A * mixLpq 2 r G := by
  have hr : 0 < r := hpr.symm.pos
  set C := ((∫⁻ y, ‖K y‖ₑ ^ q) ^ (1 / q)) ^ (2 - p) * (∫⁻ y, ‖K y‖ₑ) ^ p
  set M := mixLinf 2 A
  have hslice : ∀ h, sliceP 2 (planeConv K H) (hgt h) ≤
      C * M ^ (2 : ℝ) * sliceP r G (hgt h) ^ (2 / r) := by
    intro h
    have h1 := sliceP_two_planeConv_le hpq hp2 hK hH (hgt h)
    have h2 := sliceP_rpow_le_mul hpr hHAG hA hG (hgt h)
    have h3 : sliceP 2 A (hgt h) ^ (1 / 2 : ℝ) ≤ M :=
      le_iSup (fun h => sliceP 2 A (hgt h) ^ (1 / (2:ℝ))) h
    calc _ ≤ C * (sliceP p H (hgt h) ^ (1 / p)) ^ (2 : ℝ) := h1
      _ ≤ C * (M * sliceP r G (hgt h) ^ (1 / r)) ^ (2 : ℝ) := by
          gcongr; exact h2.trans (by gcongr)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
            show 1 / r * 2 = 2 / r by ring]
          simp only [C]; ring
  have hm := measurable_sliceP_hgt (r := r) hG
  have hm' : Measurable fun h : ℝ => sliceP r G (hgt h) ^ (2 / r) := hm.pow_const _
  have hconv : Measurable fun x => ‖planeConv K H x‖ₑ ^ (2 : ℝ) :=
    (measurable_planeConv hK hH).eNorm.pow_const _
  calc (∫⁻ x, ‖planeConv K H x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      = (∫⁻ h, sliceP 2 (planeConv K H) (hgt h)) ^ (1 / 2 : ℝ) := by
        rw [lintegral_eq_slices hconv]; rfl
    _ ≤ (∫⁻ h, C * M ^ (2 : ℝ) * sliceP r G (hgt h) ^ (2 / r)) ^ (1 / 2 : ℝ) := by
        gcongr with h; exact hslice h
    _ = (C * M ^ (2 : ℝ) * ∫⁻ h, sliceP r G (hgt h) ^ (2 / r)) ^ (1 / 2 : ℝ) := by
        rw [lintegral_const_mul _ hm']
    _ = C ^ (1 / 2 : ℝ) * M * mixLpq 2 r G := by
        unfold mixLpq
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul]
        norm_num


/-! ## Scaled product kernels -/

theorem lintegral_comp_mul_left_pos {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F (a * s) = ENNReal.ofReal a⁻¹ * ∫⁻ s, F s := by
  rw [← lintegral_map hF (measurable_const_mul a), Real.map_volume_mul_left ha.ne',
    lintegral_smul_measure, abs_of_pos (inv_pos.2 ha)]; rfl

theorem lintegral_scale1 {a : ℝ} (ha : 0 < a) {q : ℝ} (hq : 0 ≤ q) {k : ℝ → ℂ}
    (hk : Measurable k) :
    ∫⁻ s, ‖(a : ℂ) * k (a * s)‖ₑ ^ q = ENNReal.ofReal a ^ (q - 1) * ∫⁻ s, ‖k s‖ₑ ^ q := by
  have hk' : Measurable fun s => ‖k s‖ₑ ^ q := hk.eNorm.pow_const q
  have hae : ‖(a : ℂ)‖ₑ = ENNReal.ofReal a := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ha.le]
  simp_rw [eNorm_mul, hae, ENNReal.mul_rpow_of_nonneg _ _ hq]
  have hc := lintegral_comp_mul_left_pos ha hk'
  have hm : Measurable fun s => ‖k (a * s)‖ₑ ^ q := hk'.comp (measurable_const_mul a)
  rw [lintegral_const_mul _ hm, hc, ← mul_assoc]
  congr 1
  have h0 : ENNReal.ofReal a ≠ 0 := by simpa using ha
  rw [ENNReal.ofReal_inv_of_pos ha, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ h0
    ENNReal.ofReal_ne_top, sub_eq_add_neg]

/-- product kernel `μ k₁(μ s) · λ k₂(λ t)` (symbol `k̂₁(ξ₁/μ) k̂₂(ξ₂/λ)`). -/
def scaleK (μ l : ℝ) (k1 k2 : ℝ → ℂ) (y : ℝ × ℝ) : ℂ :=
  ((μ : ℂ) * k1 (μ * y.1)) * ((l : ℂ) * k2 (l * y.2))

theorem measurable_scaleK {μ l : ℝ} {k1 k2 : ℝ → ℂ} (hk1 : Measurable k1) (hk2 : Measurable k2) :
    Measurable (scaleK μ l k1 k2) := by
  unfold scaleK
  exact (measurable_const.mul (hk1.comp ((measurable_const_mul μ).comp measurable_fst))).mul
    (measurable_const.mul (hk2.comp ((measurable_const_mul l).comp measurable_snd)))

theorem lintegral_scaleK_rpow {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {q : ℝ} (hq : 0 ≤ q)
    {k1 k2 : ℝ → ℂ} (hk1 : Measurable k1) (hk2 : Measurable k2) :
    ∫⁻ y, ‖scaleK μ l k1 k2 y‖ₑ ^ q =
      ENNReal.ofReal (μ * l) ^ (q - 1) * ((∫⁻ s, ‖k1 s‖ₑ ^ q) * ∫⁻ s, ‖k2 s‖ₑ ^ q) := by
  unfold scaleK
  simp_rw [eNorm_mul (_ * _), ENNReal.mul_rpow_of_nonneg _ _ hq]
  have h1 : Measurable fun s : ℝ => ‖(μ : ℂ) * k1 (μ * s)‖ₑ ^ q :=
    ((measurable_const.mul (hk1.comp (measurable_const_mul μ))).eNorm.pow_const q)
  have h2 : Measurable fun s : ℝ => ‖(l : ℂ) * k2 (l * s)‖ₑ ^ q :=
    ((measurable_const.mul (hk2.comp (measurable_const_mul l))).eNorm.pow_const q)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    lintegral_prod_mul h1.aemeasurable h2.aemeasurable, lintegral_scale1 hμ hq hk1,
    lintegral_scale1 hl hq hk2, ENNReal.ofReal_mul hμ.le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  ring


/-- kernel constant of `T1`. -/
def boxConst (p q : ℝ) (k1 k2 : ℝ → ℂ) : ℝ≥0∞ :=
  ((((∫⁻ s, ‖k1 s‖ₑ ^ q) * ∫⁻ s, ‖k2 s‖ₑ ^ q) ^ (1 / q)) ^ (2 - p) *
    ((∫⁻ s, ‖k1 s‖ₑ) * ∫⁻ s, ‖k2 s‖ₑ) ^ p) ^ (1 / 2 : ℝ)

/-- **T1 with the box scaling**: `‖B_{μ,λ} H‖₂ ≤ C (μλ)^{1/p − 1/2} ‖A‖_{L^∞L²} ‖G‖_{L²L^r}`. -/
theorem lintegral_planeConv_scaleK_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {p q r : ℝ} (hpq : p.HolderConjugate q) (hp2 : p ≤ 2)
    (hpr : Real.HolderTriple 2 r p) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {k1 k2 : ℝ → ℂ}
    (hk1 : Measurable k1) (hk2 : Measurable k2) {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) :
    (∫⁻ x, ‖planeConv (scaleK μ l k1 k2) H x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      boxConst p q k1 k2 * ENNReal.ofReal (μ * l) ^ (1 / p - 1 / 2) *
        mixLinf 2 A * mixLpq 2 r G := by
  have hp := hpq.pos; have hq := hpq.symm.pos
  refine (lintegral_planeConv_le_mix hpq hp2 hpr hHAG (measurable_scaleK hk1 hk2) hH hA hG).trans
    (le_of_eq ?_)
  congr 2
  have h1 := lintegral_scaleK_rpow hμ hl hq.le hk1 hk2
  have h0 := lintegral_scaleK_rpow hμ hl zero_le_one hk1 hk2
  simp only [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, one_mul] at h0
  rw [h1, h0]
  set X := ENNReal.ofReal (μ * l)
  set I := (∫⁻ s, ‖k1 s‖ₑ ^ q) * ∫⁻ s, ‖k2 s‖ₑ ^ q
  set J := (∫⁻ s, ‖k1 s‖ₑ) * ∫⁻ s, ‖k2 s‖ₑ
  unfold boxConst
  have hexp : (q - 1) * (1 / q * ((2 - p) * (1 / 2))) = 1 / p - 1 / 2 := by
    have := hpq.inv_add_inv_eq_one
    have hq1 : q - 1 = q / p := by field_simp at this ⊢; linarith
    rw [hq1]; field_simp
  have h2p : (0:ℝ) ≤ 2 - p := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1 / q),
    ENNReal.mul_rpow_of_nonneg _ _ h2p, mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hexp, mul_comm]

/-- **T1 (frozen form)**, `0 < σ < 1`: `‖B_{μ,λ}(A·G)‖₂ ≤ C (μλ)^{1/2−σ/2}
‖A‖_{L^∞_{e₃}L²_{e₁₂}} ‖G‖_{L²_{e₃}L^{2/(1−σ)}_{e₁₂}}`, with
`C = boxConst (1−σ/2)⁻¹ (σ/2)⁻¹ k₁ k₂`. -/
theorem box_bernstein {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Measurable k1) (hk2 : Measurable k2)
    {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) :
    (∫⁻ x, ‖planeConv (scaleK μ l k1 k2) H x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2) *
        mixLinf 2 A * mixLpq 2 (2 / (1 - σ)) G := by
  have hpq : ((1 - σ / 2)⁻¹).HolderConjugate (σ / 2)⁻¹ :=
    Real.HolderConjugate.one_sub_inv_inv (by linarith) (by linarith)
  have hp2 : (1 - σ / 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hpr : Real.HolderTriple 2 (2 / (1 - σ)) (1 - σ / 2)⁻¹ := by
    refine ⟨?_, two_pos, div_pos two_pos (by linarith)⟩
    rw [inv_inv, inv_div]; field_simp; ring
  have := lintegral_planeConv_scaleK_le hpq hp2 hpr hμ hl hk1 hk2 hHAG hH hA hG
  have e : 1 / (1 - σ / 2)⁻¹ - 1 / 2 = 1 / 2 - σ / 2 := by rw [one_div, inv_inv]; ring
  rwa [e] at this


/-! ## M1d: the box multiplier -/

section Fourier
open Real FourierTransform

/-- **M1d (general kernel)**: `𝓕(K ⋆ f)(ξ) = (∫ e(−⟨pl y, ξ⟩) K y dy) · 𝓕 f ξ`. -/
theorem fourier_planeConv {K : ℝ × ℝ → ℂ} (hK : Integrable K) (hKm : Measurable K)
    {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (ξ : R3) :
    𝓕 (planeConv K f) ξ = (∫ y, (𝐞 (-inner ℝ (pl y) ξ) : ℂ) * K y) * 𝓕 f ξ := by
  have hm : Measurable (fun p : R3 × (ℝ × ℝ) => K p.2 * f (p.1 - pl p.2)) :=
    (hKm.comp measurable_snd).mul
      (hfm.comp (measurable_fst.sub (measurable_pl.comp measurable_snd)))
  have hint : Integrable (fun p : R3 × (ℝ × ℝ) => K p.2 * f (p.1 - pl p.2))
      (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · exact (hf.comp_sub_right (pl t)).const_mul (K t)
    · simp_rw [norm_mul]
      have : ∀ t : ℝ × ℝ, ∫ x, ‖K t‖ * ‖f (x - pl t)‖ = ‖K t‖ * ∫ x, ‖f x‖ := fun t => by
        rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖)]
      simp_rw [this]
      exact hK.norm.mul_const _
  have hint' : Integrable (fun p : R3 × (ℝ × ℝ) =>
      (𝐞 (-inner ℝ p.1 ξ) : ℂ) • (K p.2 * f (p.1 - pl p.2))) (volume.prod volume) := by
    refine hint.mono ?_ (Filter.Eventually.of_forall fun p => by simp)
    have hc : Measurable (fun p : R3 × (ℝ × ℝ) => (𝐞 (-inner ℝ p.1 ξ) : ℂ)) := by
      have := Real.continuous_fourierChar
      exact (by fun_prop : Continuous (fun p : R3 × (ℝ × ℝ) => (𝐞 (-inner ℝ p.1 ξ) : ℂ))).measurable
    exact (hc.smul hm).aestronglyMeasurable
  calc 𝓕 (planeConv K f) ξ
      = ∫ x, ∫ t, (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - pl t)) := by
        rw [Real.fourier_eq]
        congr 1; ext x
        simp_rw [planeConv, Circle.smul_def, integral_smul]
    _ = ∫ t, ∫ x, (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - pl t)) :=
        integral_integral_swap
          (f := fun x t => (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - pl t))) hint'
    _ = ∫ t, (𝐞 (-inner ℝ (pl t) ξ) : ℂ) * K t * 𝓕 f ξ := by
        congr 1; ext t
        have := integral_add_right_eq_self
          (fun x => (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - pl t))) (pl t) (μ := volume)
        rw [← this, Real.fourier_eq, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [add_sub_cancel_right, inner_add_left, neg_add,
          AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul]
        ring
    _ = _ := by rw [integral_mul_const]

theorem inner_pl (y : ℝ × ℝ) (ξ : R3) :
    inner ℝ (pl y) ξ = y.1 * inner ℝ (ev 0) ξ + y.2 * inner ℝ (ev 1) ξ := by
  simp [pl, inner_add_left, inner_smul_left]

/-- the 1D scaled Fourier transform. -/
theorem integral_fourierChar_scale {a : ℝ} (ha : 0 < a) (k : ℝ → ℂ) (c : ℝ) :
    ∫ s, (𝐞 (-(s * c)) : ℂ) * ((a : ℂ) * k (a * s)) = 𝓕 k (c / a) := by
  have h := Measure.integral_comp_mul_left (fun u : ℝ => (𝐞 (-(u * (c / a))) : ℂ) * k u) a
  calc ∫ s, (𝐞 (-(s * c)) : ℂ) * ((a : ℂ) * k (a * s))
      = ∫ s, (a : ℂ) * ((𝐞 (-(a * s * (c / a))) : ℂ) * k (a * s)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        have e : a * s * (c / a) = s * c := by field_simp
        simp only [e]; ring
    _ = (a : ℂ) * ∫ s, (𝐞 (-(a * s * (c / a))) : ℂ) * k (a * s) := integral_const_mul _ _
    _ = (a : ℂ) * (|a⁻¹| • ∫ u, (𝐞 (-(u * (c / a))) : ℂ) * k u) := by rw [← h]
    _ = 𝓕 k (c / a) := by
        rw [Real.fourier_real_eq, abs_of_pos (inv_pos.2 ha), Complex.real_smul, ← mul_assoc]
        have : (a : ℂ) * ((a⁻¹ : ℝ) : ℂ) = 1 := by
          have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
          rw [Complex.ofReal_inv]; field_simp
        rw [this, one_mul]
        simp_rw [Circle.smul_def, smul_eq_mul]

/-- **M1d**: the box plane convolution is the multiplier `𝓕k₁(⟨e₁,ξ⟩/μ) · 𝓕k₂(⟨e₂,ξ⟩/l)`. -/
theorem fourier_planeConv_scaleK {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {k1 k2 : ℝ → ℂ}
    (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1) (hk2m : Measurable k2)
    {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (ξ : R3) :
    𝓕 (planeConv (scaleK μ l k1 k2) f) ξ =
      𝓕 k1 (inner ℝ (ev 0) ξ / μ) * 𝓕 k2 (inner ℝ (ev 1) ξ / l) * 𝓕 f ξ := by
  have hs1 : Integrable fun s : ℝ => (μ : ℂ) * k1 (μ * s) :=
    ((hk1.comp_mul_left' hμ.ne').const_mul _)
  have hs2 : Integrable fun s : ℝ => (l : ℂ) * k2 (l * s) :=
    ((hk2.comp_mul_left' hl.ne').const_mul _)
  have hKi : Integrable (scaleK μ l k1 k2) := by
    unfold scaleK
    exact hs1.mul_prod hs2
  rw [fourier_planeConv hKi (measurable_scaleK hk1m hk2m) hf hfm]
  congr 1
  simp_rw [inner_pl, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, scaleK]
  have : ∀ y : ℝ × ℝ, (𝐞 (-(y.1 * inner ℝ (ev 0) ξ)) : ℂ) * (𝐞 (-(y.2 * inner ℝ (ev 1) ξ)) : ℂ) *
      ((μ : ℂ) * k1 (μ * y.1) * ((l : ℂ) * k2 (l * y.2))) =
      ((𝐞 (-(y.1 * inner ℝ (ev 0) ξ)) : ℂ) * ((μ : ℂ) * k1 (μ * y.1))) *
      ((𝐞 (-(y.2 * inner ℝ (ev 1) ξ)) : ℂ) * ((l : ℂ) * k2 (l * y.2))) := fun y => by ring
  simp_rw [this]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (fun s => (𝐞 (-(s * inner ℝ (ev 0) ξ)) : ℂ) * ((μ : ℂ) * k1 (μ * s)))
      (fun t => (𝐞 (-(t * inner ℝ (ev 1) ξ)) : ℂ) * ((l : ℂ) * k2 (l * t))),
    integral_fourierChar_scale hμ, integral_fourierChar_scale hl]

end Fourier


/-! ## Finiteness of the kernel constant -/

theorem lintegral_rpow_ne_top_schwartz (k : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ s, ‖k s‖ₑ ^ q ≠ ⊤ := by
  have h := (k.memLp (ENNReal.ofReal q)).eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hq) ENNReal.ofReal_ne_top
    k.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le] at h
  exact h.ne

theorem boxConst_ne_top {p q : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 2) (hq : 0 < q) {k1 k2 : ℝ → ℂ}
    (h1q : ∫⁻ s, ‖k1 s‖ₑ ^ q ≠ ⊤) (h2q : ∫⁻ s, ‖k2 s‖ₑ ^ q ≠ ⊤)
    (h1 : ∫⁻ s, ‖k1 s‖ₑ ≠ ⊤) (h2 : ∫⁻ s, ‖k2 s‖ₑ ≠ ⊤) : boxConst p q k1 k2 ≠ ⊤ := by
  unfold boxConst
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ?_ ?_)
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top h1q h2q))
  · exact ENNReal.rpow_ne_top_of_nonneg hp (ENNReal.mul_ne_top h1 h2)

/-- `boxConst` is finite for Schwartz kernels. -/
theorem boxConst_schwartz_ne_top {p q : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 2) (hq : 0 < q)
    (k1 k2 : SchwartzMap ℝ ℂ) : boxConst p q k1 k2 ≠ ⊤ := by
  have h := fun (k : SchwartzMap ℝ ℂ) => by
    simpa using lintegral_rpow_ne_top_schwartz k zero_lt_one
  exact boxConst_ne_top hp hp2 hq (lintegral_rpow_ne_top_schwartz k1 hq)
    (lintegral_rpow_ne_top_schwartz k2 hq) (h k1) (h k2)

/-! ## A general frame `V e₁, V e₂, V e₃` -/

/-- plane convolution in the frame `V`: `∫ K(y) f(x − V(pl y)) dy`. -/
def planeConvF (V : R3 ≃ₗᵢ[ℝ] R3) (K : ℝ × ℝ → ℂ) (f : R3 → ℂ) (x : R3) : ℂ :=
  ∫ y, K y * f (x - V (pl y))

theorem planeConvF_eq (V : R3 ≃ₗᵢ[ℝ] R3) (K : ℝ × ℝ → ℂ) (f : R3 → ℂ) :
    planeConvF V K f = planeConv K (f ∘ V) ∘ V.symm := by
  funext x
  simp only [planeConvF, planeConv, Function.comp_apply, map_sub,
    LinearIsometryEquiv.apply_symm_apply]

theorem lintegral_comp_symm (V : R3 ≃ₗᵢ[ℝ] R3) (F : R3 → ℝ≥0∞) :
    ∫⁻ x, F (V.symm x) = ∫⁻ x, F x :=
  V.symm.measurePreserving.lintegral_comp_emb V.symm.toHomeomorph.measurableEmbedding F

/-- **T1 in the frame `V`**: norms of `A ∘ V`, `G ∘ V` are the mixed norms in the frame
`V e₁, V e₂, V e₃`. -/
theorem box_bernstein_frame {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (V : R3 ≃ₗᵢ[ℝ] R3) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Measurable k1) (hk2 : Measurable k2)
    {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) :
    (∫⁻ x, ‖planeConvF V (scaleK μ l k1 k2) H x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2) *
        mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V) := by
  rw [planeConvF_eq]
  have := lintegral_comp_symm V (fun x => ‖planeConv (scaleK μ l k1 k2) (H ∘ V) x‖ₑ ^ (2 : ℝ))
  simp only [Function.comp_apply] at this ⊢
  rw [this]
  exact box_bernstein hσ0 hσ1 hμ hl hk1 hk2 (fun x => hHAG (V x)) (hH.comp V.continuous.measurable)
    (hA.comp V.continuous.measurable) (hG.comp V.continuous.measurable)

section FourierF
open Real FourierTransform

/-- **M1d in the frame `V`**: symbol `𝓕k₁(⟨V e₁, ξ⟩/μ) · 𝓕k₂(⟨V e₂, ξ⟩/l)`. -/
theorem fourier_planeConvF_scaleK (V : R3 ≃ₗᵢ[ℝ] R3) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1)
    (hk2m : Measurable k2) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (ξ : R3) :
    𝓕 (planeConvF V (scaleK μ l k1 k2) f) ξ =
      𝓕 k1 (inner ℝ (V (ev 0)) ξ / μ) * 𝓕 k2 (inner ℝ (V (ev 1)) ξ / l) * 𝓕 f ξ := by
  have hfV : Integrable (f ∘ V) := V.measurePreserving.integrable_comp_emb
    V.toHomeomorph.measurableEmbedding |>.2 hf
  rw [planeConvF_eq, show (planeConv (scaleK μ l k1 k2) (f ∘ V) ∘ V.symm) =
      planeConv (scaleK μ l k1 k2) (f ∘ V) ∘ (V.symm : R3 ≃ₗᵢ[ℝ] R3) from rfl,
    Real.fourier_comp_linearIsometry, fourier_planeConv_scaleK hμ hl hk1 hk2 hk1m hk2m hfV
      (hfm.comp V.continuous.measurable), Real.fourier_comp_linearIsometry]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  rw [← V.inner_map_map (ev 0), ← V.inner_map_map (ev 1)]
  simp

end FourierF

end MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
