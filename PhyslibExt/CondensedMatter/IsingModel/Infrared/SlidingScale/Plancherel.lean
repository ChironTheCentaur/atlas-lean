/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.ScaleSum
import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity

/-!
# Plancherel on `ℤ^d` for finitely supported functions

For real functions on `ℤ^d` with finite support, `trig b q = ∑ b x e^{i q · x}`, `Δ` the lattice
Laplacian (`latLap`) and `T_s = 1 / (1 + s² ω)`:

* `pairing_sq_le`: `(∑ b v)² ≤ (2π)^{-d} ∫ ‖trig b‖² T_s² · ∑ (v - s² Δ v)²`;
* `quadForm_eq_integral`: `∑ b x b y G (y - x) = (2π)^{-d} ∫ ‖trig b‖² Ĝ` for the free Ising
  two-point function `G` when it is summable.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset MeasureTheory Filter
open StatMech.Lattice StatMech.Ising.Triviality StatMech.Ising.Scaling

variable {d : ℕ} {β : ℝ}

/-- `∑ b x e^{i q · x}`. -/
noncomputable def trig (b : (Fin d → ℤ) → ℝ) (q : Fin d → ℝ) : ℂ :=
  ∑' x, (b x : ℂ) * Complex.exp (dotZ q x * Complex.I)

lemma trig_eq_sum {b : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)} (hb : ∀ x ∉ S, b x = 0)
    (q : Fin d → ℝ) : trig b q = ∑ x ∈ S, (b x : ℂ) * Complex.exp (dotZ q x * Complex.I) :=
  tsum_eq_sum fun x hx => by simp [hb x hx]

lemma continuous_trig {b : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)} (hb : ∀ x ∉ S, b x = 0) :
    Continuous (trig b) := by
  rw [funext (trig_eq_sum hb)]
  refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
  have := continuous_dotZ x
  fun_prop

/-- The real part of a product of two transforms. -/
lemma re_trig_mul_conj {b v : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)}
    (hb : ∀ x ∉ S, b x = 0) (hv : ∀ x ∉ S, v x = 0) (q : Fin d → ℝ) :
    (trig b q * (starRingEnd ℂ) (trig v q)).re =
      ∑ x ∈ S, ∑ y ∈ S, b x * v y * Real.cos (dotZ q (y - x)) := by
  rw [trig_eq_sum hb, trig_eq_sum hv, map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  congr 1
  have : (dotZ q x : ℂ) * Complex.I + dotZ q y * -Complex.I =
      ((dotZ q x - dotZ q y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re, dotZ_sub, ← Real.cos_neg]
  congr 1; ring

lemma norm_trig_sq {b : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)} (hb : ∀ x ∉ S, b x = 0)
    (q : Fin d → ℝ) : ‖trig b q‖ ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, b x * b y * Real.cos (dotZ q (y - x)) := by
  rw [← re_trig_mul_conj hb hb, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Orthogonality of the characters. -/
lemma integral_cos_dotZ (z : Fin d → ℤ) :
    ∫ q, Real.cos (dotZ q z) ∂(momCube d) = if z = 0 then (2 * Real.pi) ^ d else 0 := by
  let f : Fin d → ℝ → ℂ := fun i t => Complex.exp (z i * t * Complex.I)
  have hf : ∀ i, Integrable (f i) momMeasure := fun i => by
    refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun t => ?_)
    have := Complex.norm_exp_ofReal_mul_I (z i * t)
    push_cast at this
    exact this.le
  have h1 : ∀ q : Fin d → ℝ, Real.cos (dotZ q z) = Complex.reCLM (∏ i, f i (q i)) := fun q => by
    simp only [f, ← Complex.exp_sum, Complex.reCLM_apply]
    rw [← Complex.exp_ofReal_mul_I_re, dotZ]
    congr 2
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  rw [momCube, Complex.reCLM.integral_comp_comm (Integrable.fintype_prod hf),
    integral_fintype_prod_eq_prod f]
  simp only [f, integral_exp_int, Complex.reCLM_apply]
  split_ifs with hz
  · subst hz
    simp only [Pi.zero_apply, ite_true, prod_const, card_univ, Fintype.card_fin]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), Complex.zero_re]

lemma integrable_cos_dotZ (z : Fin d → ℤ) :
    Integrable (fun q => Real.cos (dotZ q z)) (momCube d) :=
  Integrable.of_bound (C := 1) (Real.continuous_cos.comp (continuous_dotZ z)).aestronglyMeasurable
    (Eventually.of_forall fun _ => Real.abs_cos_le_one _)

/-- **Parseval** for two finitely supported functions. -/
lemma integral_re_trig {b v : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)}
    (hb : ∀ x ∉ S, b x = 0) (hv : ∀ x ∉ S, v x = 0) :
    ∫ q, (trig b q * (starRingEnd ℂ) (trig v q)).re ∂(momCube d) =
      (2 * Real.pi) ^ d * ∑ x ∈ S, b x * v x := by
  simp_rw [re_trig_mul_conj hb hv]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (integrable_cos_dotZ _).const_mul _, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [integral_finsetSum _ fun y _ => (integrable_cos_dotZ _).const_mul _]
  simp_rw [integral_const_mul, integral_cos_dotZ, sub_eq_zero]
  rw [sum_eq_single x (fun y _ hy => by rw [ite_eq_right hy, mul_zero]) fun h => absurd hx h,
    ite_eq_left rfl]
  ring

lemma integral_norm_trig_sq {b : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)}
    (hb : ∀ x ∉ S, b x = 0) :
    ∫ q, ‖trig b q‖ ^ 2 ∂(momCube d) = (2 * Real.pi) ^ d * ∑ x ∈ S, b x ^ 2 := by
  have h := integral_re_trig hb hb
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, ← sq] at h
  exact h

/-! ### The Laplacian -/

/-- The lattice Laplacian. -/
def latLap (v : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ i, (v (x + Pi.single i 1) + v (x - Pi.single i 1) - 2 * v x)

lemma trig_shift (v : (Fin d → ℤ) → ℝ) (e : Fin d → ℤ) (q : Fin d → ℝ) :
    trig (fun x => v (x + e)) q = Complex.exp (-(dotZ q e * Complex.I)) * trig v q := by
  rw [trig, trig, ← (Equiv.addRight e).tsum_eq
    (fun x => (v x : ℂ) * Complex.exp (dotZ q x * Complex.I)), ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [Equiv.coe_addRight, dotZ_add]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma dotZ_single (q : Fin d → ℝ) (i : Fin d) : dotZ q (Pi.single i 1) = q i := by
  simp [dotZ, Pi.single_apply]

lemma summable_trig {b : (Fin d → ℤ) → ℝ} (hb : (Function.support b).Finite) (q : Fin d → ℝ) :
    Summable fun x => (b x : ℂ) * Complex.exp (dotZ q x * Complex.I) :=
  summable_of_hasFiniteSupport (hb.subset fun x hx => by
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx ⊢
    exact_mod_cast hx.1)

lemma trig_latLap {v : (Fin d → ℤ) → ℝ} (hv : (Function.support v).Finite) (q : Fin d → ℝ) :
    trig (latLap v) q = -(latSymbol q : ℂ) * trig v q := by
  have hs : ∀ e : Fin d → ℤ, Summable fun x =>
      (v (x + e) : ℂ) * Complex.exp (dotZ q x * Complex.I) := fun e =>
    summable_trig (b := fun x => v (x + e)) (hv.preimage (add_left_injective e).injOn) q
  have h1 : ∀ i, HasSum (fun x => ((v (x + Pi.single i 1) + v (x - Pi.single i 1) -
      2 * v x : ℝ) : ℂ) * Complex.exp (dotZ q x * Complex.I))
      ((2 * Real.cos (q i) - 2 : ℝ) * trig v q) := fun i => by
    have a1 := (hs (Pi.single i 1)).hasSum
    have a2 := (hs (-Pi.single i 1)).hasSum
    have a3 := ((summable_trig hv q).hasSum).mul_left 2
    have b1 := trig_shift v (Pi.single i 1) q
    have b2 := trig_shift v (-Pi.single i 1) q
    have h := (a1.add a2).sub a3
    change HasSum _ (trig (fun x => v (x + Pi.single i 1)) q +
      trig (fun x => v (x + -Pi.single i 1)) q - 2 * trig v q) at h
    rw [b1, b2] at h
    have e : dotZ q (-Pi.single i 1) = -q i := by
      rw [← zero_sub, dotZ_sub, dotZ_single]; simp [dotZ]
    rw [e, dotZ_single] at h
    convert h using 1
    · funext x
      rw [sub_eq_add_neg x]
      push_cast
      ring
    · rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat,
        Complex.two_cos]
      push_cast
      ring_nf
  have h2 := (hasSum_sum (s := univ) fun i _ => h1 i).tsum_eq
  have h3 : trig (latLap v) q = ∑' x, ∑ i, ((v (x + Pi.single i 1) + v (x - Pi.single i 1) -
      2 * v x : ℝ) : ℂ) * Complex.exp (dotZ q x * Complex.I) := by
    unfold trig latLap
    refine tsum_congr fun x => ?_
    rw [Complex.ofReal_sum, sum_mul]
  rw [h3, h2, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_neg]
  congr 2
  rw [latSymbol, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- `(1 - s² Δ) v`. -/
def scaleOp (s : ℕ) (v : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ := v x - (s : ℝ) ^ 2 * latLap v x

lemma trig_scaleOp (s : ℕ) {v : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)}
    (hv : ∀ x ∉ S, v x = 0) (hu : ∀ x ∉ S, scaleOp s v x = 0) (q : Fin d → ℝ) :
    trig v q = scaleMult s q * trig (scaleOp s v) q := by
  have hvS : (Function.support v).Finite :=
    S.finite_toSet.subset fun x hx => by_contra fun h => hx (hv x h)
  have huS : (Function.support (scaleOp s v)).Finite :=
    S.finite_toSet.subset fun x hx => by_contra fun h => hx (hu x h)
  have h0 := latSymbol_nonneg q
  have hne : ((1 + (s : ℝ) ^ 2 * latSymbol q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + (s : ℝ) ^ 2 * latSymbol q).ne'
  have h1 : trig (scaleOp s v) q = ((1 + (s : ℝ) ^ 2 * latSymbol q : ℝ) : ℂ) * trig v q := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have : scaleOp 0 v = v := by funext x; simp [scaleOp]
      rw [this]; simp
    · have hs' : ((s : ℝ) ^ 2) ≠ 0 := by positivity
      have hlS : (Function.support (latLap v)).Finite := by
        refine (hvS.union huS).subset fun x hx => ?_
        by_contra hc
        simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
        have := hc.2
        rw [scaleOp, hc.1, zero_sub, neg_eq_zero, mul_eq_zero] at this
        exact hx (this.resolve_left hs')
      have h2 := (summable_trig hvS q).tsum_sub ((summable_trig hlS q).mul_left ((s : ℂ) ^ 2))
      rw [tsum_mul_left] at h2
      change _ = trig v q - (s : ℂ) ^ 2 * trig (latLap v) q at h2
      rw [trig_latLap hvS] at h2
      calc trig (scaleOp s v) q = _ := tsum_congr fun x => by
            simp only [scaleOp]; push_cast; ring
        _ = _ := h2
        _ = _ := by push_cast; ring
  rw [h1, ← mul_assoc, scaleMult, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity)]
  simp

/-- Cauchy–Schwarz for two continuous bounded functions on the momentum cube. -/
lemma sq_integral_mul_le {f g : (Fin d → ℝ) → ℝ} (hf : Integrable (fun q => f q ^ 2) (momCube d))
    (hg : Integrable (fun q => g q ^ 2) (momCube d))
    (hfg : Integrable (fun q => f q * g q) (momCube d)) :
    (∫ q, f q * g q ∂(momCube d)) ^ 2 ≤
      (∫ q, f q ^ 2 ∂(momCube d)) * ∫ q, g q ^ 2 ∂(momCube d) := by
  have h : ∀ t : ℝ, 0 ≤ (∫ q, g q ^ 2 ∂(momCube d)) * (t * t) +
      (-2 * ∫ q, f q * g q ∂(momCube d)) * t + ∫ q, f q ^ 2 ∂(momCube d) := fun t => by
    have h1 : 0 ≤ ∫ q, (f q - t * g q) ^ 2 ∂(momCube d) := integral_nonneg fun q => sq_nonneg _
    have h2 : ∀ q, (f q - t * g q) ^ 2 = f q ^ 2 - 2 * t * (f q * g q) + t ^ 2 * g q ^ 2 :=
      fun q => by ring
    simp_rw [h2] at h1
    have h3 := integral_add (hf.sub (hfg.const_mul (2 * t))) (hg.const_mul (t ^ 2))
    have h4 := integral_sub hf (hfg.const_mul (2 * t))
    rw [integral_const_mul] at h3 h4
    simp only [Pi.sub_apply] at h3
    rw [h3, h4] at h1
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

lemma integrable_of_continuous {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (momCube d) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound (C := C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_momCube] with q hq
  exact hC q fun i _ => abs_le.mp (hq i).1

lemma continuous_latSymbol : Continuous (latSymbol (d := d)) := by
  unfold latSymbol; fun_prop

lemma continuous_scaleMult (s : ℕ) : Continuous (scaleMult (d := d) s) := by
  unfold scaleMult
  have h := continuous_latSymbol (d := d)
  refine Continuous.inv₀ (by fun_prop) fun q => ?_
  have := latSymbol_nonneg q
  positivity

/-- **The pairing at scale `s`**. -/
theorem pairing_sq_le (s : ℕ) {b v : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)}
    (hb : ∀ x ∉ S, b x = 0) (hv : ∀ x ∉ S, v x = 0) (hu : ∀ x ∉ S, scaleOp s v x = 0) :
    (2 * Real.pi) ^ d * (∑ x ∈ S, b x * v x) ^ 2 ≤
      (∫ q, ‖trig b q‖ ^ 2 * scaleMult s q ^ 2 ∂(momCube d)) *
        ∑ x ∈ S, scaleOp s v x ^ 2 := by
  have hcb := (continuous_trig hb).norm
  have hcu := (continuous_trig hu).norm
  have hcm := continuous_scaleMult (d := d) s
  set f : (Fin d → ℝ) → ℝ := fun q => ‖trig b q‖ * scaleMult s q with hf
  set g : (Fin d → ℝ) → ℝ := fun q => ‖trig (scaleOp s v) q‖ with hg
  have hcf : Continuous f := hcb.mul hcm
  have h1 : |(2 * Real.pi) ^ d * ∑ x ∈ S, b x * v x| ≤ ∫ q, f q * g q ∂(momCube d) := by
    rw [← integral_re_trig hb hv]
    refine (abs_integral_le_integral_abs).trans (integral_mono ?_
      (integrable_of_continuous (hcf.mul hcu)) fun q => ?_)
    · refine (integrable_of_continuous ?_).abs
      exact Complex.continuous_re.comp ((continuous_trig hb).mul
        (Complex.continuous_conj.comp (continuous_trig hv)))
    · refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, Complex.norm_conj, trig_scaleOp s hv hu, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (scaleMult_pos s q).le]
      simp only [hf, hg]
      ring
  have h2 := sq_integral_mul_le (integrable_of_continuous (hcf.pow 2))
    (integrable_of_continuous (hcu.pow 2)) (integrable_of_continuous (hcf.mul hcu))
  have h3 := integral_norm_trig_sq hu
  have h4 : ∀ q, f q ^ 2 = ‖trig b q‖ ^ 2 * scaleMult s q ^ 2 := fun q => mul_pow _ _ _
  simp only [h4] at h2
  change _ ≤ _ * ∫ q, ‖trig (scaleOp s v) q‖ ^ 2 ∂(momCube d) at h2
  rw [h3] at h2
  have h5 : ((2 * Real.pi) ^ d * ∑ x ∈ S, b x * v x) ^ 2 ≤ _ :=
    (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2)
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc (2 * Real.pi) ^ d * ((2 * Real.pi) ^ d * (∑ x ∈ S, b x * v x) ^ 2)
      = ((2 * Real.pi) ^ d * ∑ x ∈ S, b x * v x) ^ 2 := by ring
    _ ≤ _ := h5
    _ = _ := by ring

/-! ### The quadratic form of the two-point function -/

/-- **Fourier inversion** for the summable two-point function. -/
lemma integral_shat_mul_cos (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint d β))
    (z : Fin d → ℤ) :
    ∫ q, shat d β q * Real.cos (dotZ q z) ∂(momCube d) =
      (2 * Real.pi) ^ d * freePhysTwoPoint d β z := by
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun x q =>
    freePhysTwoPoint d β x * (Real.cos (dotZ q x) * Real.cos (dotZ q z))
  have hcc : ∀ x : Fin d → ℤ, Continuous fun q => Real.cos (dotZ q x) * Real.cos (dotZ q z) :=
    fun x => (Real.continuous_cos.comp (continuous_dotZ x)).mul
      (Real.continuous_cos.comp (continuous_dotZ z))
  have hbd : ∀ x q, ‖F x q‖ ≤ |freePhysTwoPoint d β x| := fun x q => by
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1))
  have hFi : ∀ x, Integrable (F x) (momCube d) := fun x =>
    integrable_of_continuous (continuous_const.mul (hcc x))
  have hsum : Summable fun x => ∫ q, ‖F x q‖ ∂(momCube d) := by
    refine Summable.of_nonneg_of_le (fun x => integral_nonneg fun q => norm_nonneg _) (fun x => ?_)
      (hS.abs.mul_right ((momCube d).real Set.univ))
    refine (integral_mono (hFi x).norm (integrable_const _) (hbd x)).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]
  have hH := (hasSum_integral_of_summable_integral_norm hFi hsum).tsum_eq
  have h1 : ∀ x, ∫ q, F x q ∂(momCube d) = (2 * Real.pi) ^ d * (freePhysTwoPoint d β x *
      (((if x = z then 1 else 0) + if x = -z then 1 else 0) / 2)) := fun x => by
    rw [integral_const_mul]
    have h2 : ∀ q : Fin d → ℝ, Real.cos (dotZ q x) * Real.cos (dotZ q z) =
        2⁻¹ * (Real.cos (dotZ q (x - z)) + Real.cos (dotZ q (x + z))) := fun q => by
      rw [dotZ_sub, dotZ_add, Real.cos_sub, Real.cos_add]; ring
    simp_rw [h2]
    rw [integral_const_mul, integral_add (integrable_cos_dotZ _) (integrable_cos_dotZ _),
      integral_cos_dotZ, integral_cos_dotZ]
    simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
    split_ifs <;> ring
  have heven : freePhysTwoPoint d β (-z) = freePhysTwoPoint d β z :=
    le_antisymm (freePhysTwoPoint_le_of_abs_le hβ fun k => by simp)
      (freePhysTwoPoint_le_of_abs_le hβ fun k => by simp)
  have h3 : ∑' x, ∫ q, F x q ∂(momCube d) = (2 * Real.pi) ^ d * freePhysTwoPoint d β z := by
    simp_rw [h1]
    rw [tsum_mul_left]
    congr 1
    have h4 : HasSum (fun x => freePhysTwoPoint d β x * (if x = z then 1 else 0))
        (freePhysTwoPoint d β z) := by
      simpa using hasSum_ite_eq z (freePhysTwoPoint d β z) |>.congr_fun (g := fun x =>
        freePhysTwoPoint d β x * (if x = z then 1 else 0)) fun x => by
          by_cases h : x = z <;> simp [h]
    have h5 : HasSum (fun x => freePhysTwoPoint d β x * (if x = -z then 1 else 0))
        (freePhysTwoPoint d β z) := by
      rw [← heven]
      simpa using hasSum_ite_eq (-z) (freePhysTwoPoint d β (-z)) |>.congr_fun (g := fun x =>
        freePhysTwoPoint d β x * (if x = -z then 1 else 0)) fun x => by
          by_cases h : x = -z <;> simp [h]
    have h6 := ((h4.add h5).div_const 2).tsum_eq
    rw [add_self_div_two] at h6
    rw [← h6]
    exact tsum_congr fun x => by ring
  rw [← h3, hH]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [F, shat, fourierCos]
  rw [← tsum_mul_right]
  exact tsum_congr fun x => by ring

/-- **The quadratic form as an integral**. -/
theorem quadForm_eq_integral (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint d β))
    {b : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)} (hb : ∀ x ∉ S, b x = 0) :
    (2 * Real.pi) ^ d * ∑ x ∈ S, ∑ y ∈ S, b x * b y * freePhysTwoPoint d β (y - x) =
      ∫ q, ‖trig b q‖ ^ 2 * shat d β q ∂(momCube d) := by
  have h1 : ∀ q, ‖trig b q‖ ^ 2 * shat d β q = ∑ x ∈ S, ∑ y ∈ S,
      b x * b y * (shat d β q * Real.cos (dotZ q (y - x))) := fun q => by
    rw [norm_trig_sq hb, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by ring
  have hi : ∀ z, Integrable (fun q => shat d β q * Real.cos (dotZ q z)) (momCube d) := fun z =>
    integrable_of_continuous ((continuous_shat hS).mul
      (Real.continuous_cos.comp (continuous_dotZ z)))
  simp_rw [h1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi _).const_mul _,
    mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hi _).const_mul _, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_shat_mul_cos hβ hS]
  ring

end StatMech.Ising.Infrared.SlidingScale
