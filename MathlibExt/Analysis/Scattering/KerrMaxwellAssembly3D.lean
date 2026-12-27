/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellPlane3D
public import MathlibExt.Analysis.Scattering.QuadGradAssembly3D
public import MathlibExt.Analysis.Scattering.QuasiTensorPropF3D

/-!
# Kerr Maxwell R5: sizes, the `T⁻⁸` tail and the assembly of Theorem K

Rung R5 of `kerr-maxwell-stab` (`PAPER_STEP.md` §6).
* **Lemma X_K** (Lean form): a plane wave `p e^{iζ·x}` has `C⁴(Q̄)` size
  `‖p‖ e^{π Z} (1 + Z)⁴`, `Z = Σ|ζᵢ|` (`c4LeV_planeWave`).
* **Lemma T** for `∂ᵢ∂ⱼd` and the **`T⁻⁸` tail**: `(2π)⁻³∫d² ≤ (2⌈T⌉+1)³B² +
  T⁻⁸ Σᵢⱼ (2π)⁻³∫(Δ∂ᵢ∂ⱼd)²` (`parseval_split8`), the lattice count being `card_boxF`.
* **Assembly** (`kerrStab_of_PK`, `kerrStabThmK_of_PK`): Theorem K from one named input,
  `KerrPKInput`, which is Lemma P_K of the paper (phase average, Green identity, uniqueness of
  small solutions, third-order expansion). **Theorem K is not proved until `KerrPKInput` is.**
  Choice: `ε = e^{−8πT}`, `δ = ε⁵`, so `T = log(1/δ)/(40π)` and `C = √(1+36M²)(40π)⁴`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-! ### Lemma X_K: the `C⁴` size of a plane wave -/

lemma norm_pwL_le (ζ : Fin 3 → ℂ) : ‖pwL ζ‖ ≤ zN ζ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zN_nonneg ζ) fun x => ?_
  rw [pwL_apply, zN, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)

lemma re_pwL_le (ζ : Fin 3 → ℂ) {x : R3} (hx : x ∈ cubeQc) : (pwL ζ x).re ≤ π * zN ζ := by
  rw [pwL_apply, Complex.re_sum, zN, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hxj := hx j (mem_univ _)
  have e : (Complex.I * ζ j * (x j : ℂ)).re = -(ζ j).im * x j := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [e]
  calc -(ζ j).im * x j ≤ |(ζ j).im| * x j :=
        mul_le_mul_of_nonneg_right (neg_le_abs _) hxj.1
    _ ≤ ‖ζ j‖ * π := mul_le_mul (Complex.abs_im_le_norm _) hxj.2 hxj.1 (norm_nonneg _)
    _ = π * ‖ζ j‖ := mul_comm _ _

/-- `z ↦ z • p`. -/
def smulP (p : Fin 3 → ℂ) : ℂ →L[ℝ] (Fin 3 → ℂ) := (ContinuousLinearMap.id ℝ ℂ).smulRight p

lemma norm_smulP_le (p : Fin 3 → ℂ) : ‖smulP p‖ ≤ ‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun z => ?_
  simp [smulP, norm_smul, mul_comm]

lemma planeWave_eq (ζ p : Fin 3 → ℂ) :
    planeWave ζ p = smulP p ∘ ((fun w : ℂ => 1 * Complex.exp w) ∘ pwL ζ) := by
  funext y l
  simp [planeWave, smulP, mul_comm]

lemma norm_iteratedFDeriv_planeWave_le (ζ p : Fin 3 → ℂ) (n : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ n (planeWave ζ p) x‖ ≤ ‖p‖ * Real.exp (pwL ζ x).re * ‖pwL ζ‖ ^ n := by
  set h : ℂ → ℂ := fun w => 1 * Complex.exp w
  have hh : ContDiff ℝ ⊤ h := contDiff_const.mul Complex.contDiff_exp
  have hcomp : ContDiff ℝ ⊤ (h ∘ pwL ζ) := hh.comp (pwL ζ).contDiff
  rw [planeWave_eq, (smulP p).iteratedFDeriv_comp_left (hcomp.contDiffAt (x := x))
    (by exact_mod_cast le_top)]
  refine ((smulP p).norm_compContinuousMultilinearMap_le _).trans ?_
  rw [(pwL ζ).iteratedFDeriv_comp_right hh x (by exact_mod_cast le_top)]
  have h2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n h (pwL ζ x)) (fun _ : Fin n => pwL ζ)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  have h3 := norm_iteratedFDeriv_cexp_mul 1 n (pwL ζ x)
  rw [norm_one, one_mul] at h3
  calc ‖smulP p‖ * ‖(iteratedFDeriv ℝ n h (pwL ζ x)).compContinuousLinearMap
        fun _ => pwL ζ‖ ≤ ‖p‖ * (Real.exp (pwL ζ x).re * ‖pwL ζ‖ ^ n) := by
        gcongr
        · exact norm_smulP_le p
        · exact h2.trans (by gcongr)
    _ = ‖p‖ * Real.exp (pwL ζ x).re * ‖pwL ζ‖ ^ n := by ring

/-- The `C⁴(Q̄)` size of `p e^{iζ·x}`. -/
def sizeK (p ζ : Fin 3 → ℂ) : ℝ := ‖p‖ * Real.exp (π * zN ζ) * (1 + zN ζ) ^ 4

/-- **Lemma X_K** (Lean form). -/
theorem c4LeV_planeWave (ζ p : Fin 3 → ℂ) : C4LeV (planeWave ζ p) (sizeK p ζ) := by
  intro x hx n hn
  refine (norm_iteratedFDeriv_planeWave_le ζ p n x).trans ?_
  have hZ := zN_nonneg ζ
  have h1 : ‖pwL ζ‖ ^ n ≤ (1 + zN ζ) ^ 4 :=
    calc ‖pwL ζ‖ ^ n ≤ (1 + zN ζ) ^ n := by
          gcongr; exact (norm_pwL_le ζ).trans (by linarith)
      _ ≤ (1 + zN ζ) ^ 4 := pow_le_pow_right₀ (by linarith) hn
  unfold sizeK
  gcongr
  exact re_pwL_le ζ hx

lemma norm_le_one_of_nsq {p : Fin 3 → ℂ} (hp : nsq p = 1) : ‖p‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h : ‖p i‖ ^ 2 ≤ nsq p :=
    Finset.single_le_sum (f := fun j => ‖p j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hp] at h
  nlinarith [norm_nonneg (p i)]

lemma zN_le_of_nsq {ζ : Fin 3 → ℂ} {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (h : nsq ζ ≤ 2 * t ^ 2 + k ^ 2) : zN ζ ≤ 3 * (t + k) := by
  have hs : zN ζ ^ 2 ≤ 3 * nsq ζ := by
    simp only [zN, nsq, Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖ζ 0‖ - ‖ζ 1‖), sq_nonneg (‖ζ 1‖ - ‖ζ 2‖),
      sq_nonneg (‖ζ 0‖ - ‖ζ 2‖)]
  have hz := zN_nonneg ζ
  nlinarith [mul_nonneg ht hk]

/-- Size of a unit plane wave with `|ζ|² ≤ 2t² + k²`. -/
lemma c4LeV_planeWave_of {ζ p : Fin 3 → ℂ} {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hp : nsq p = 1) (hζ : nsq ζ ≤ 2 * t ^ 2 + k ^ 2) :
    C4LeV (planeWave ζ p) (Real.exp (π * (3 * (t + k))) * (1 + 3 * (t + k)) ^ 4) := by
  intro x hx n hn
  refine (c4LeV_planeWave ζ p x hx n hn).trans ?_
  have hz := zN_le_of_nsq ht hk hζ
  have hz0 := zN_nonneg ζ
  unfold sizeK
  calc ‖p‖ * Real.exp (π * zN ζ) * (1 + zN ζ) ^ 4
      ≤ 1 * Real.exp (π * (3 * (t + k))) * (1 + 3 * (t + k)) ^ 4 := by
        gcongr
        · exact norm_le_one_of_nsq hp
    _ = _ := by ring


lemma c4LeV_mono {v : VF} {m m' : ℝ} (h : C4LeV v m) (hm : m ≤ m') : C4LeV v m' :=
  fun x hx n hn => (h x hx n hn).trans hm

/-! ### Lemma T for `∂ᵢ∂ⱼd`: the `T⁻⁸` tail and the lattice count -/

lemma kn_sq' (k : Z3) : kn k ^ 2 = ∑ j, ((k j : ℝ)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Parseval split, exponent 8.** If `|ĝ_k| ≤ B` for `|k| < T`, then
`(2π)⁻³∫g² ≤ (2⌈T⌉+1)³B² + T⁻⁸ Σᵢⱼ (2π)⁻³∫(Δ∂ᵢ∂ⱼg)²` (`|k|⁸ = Σᵢⱼ kᵢ²kⱼ²|k|⁴`). -/
theorem parseval_split8 {a : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hg : ContDiff ℝ 4 g)
    (hs : tsupport g ⊆ cubeK a) {T B : ℝ} (hT : 0 < T)
    (hB : ∀ k, kn k < T → ‖cf g k‖ ≤ B) :
    ((2 * π) ^ 3)⁻¹ * ∫ x, g x ^ 2 ≤ (2 * ⌈T⌉₊ + 1) ^ 3 * B ^ 2 +
      (T ^ 8)⁻¹ * ∑ i, ∑ j, ((2 * π) ^ 3)⁻¹ * ∫ x, (lap (pd i (pd j g)) x) ^ 2 := by
  have hgc : HasCompactSupport g := hasCompactSupport_of_cubeK hs
  have h1 := hasSum_norm_cf_sq ha hg.continuous (nearFace_of_tsupport ha.le hs)
  have hd1 : ∀ j, ContDiff ℝ 3 (pd j g) := fun j =>
    QuadGradForward3D.contDiff_pd (n := 3) hg j
  have hd : ∀ i j, ContDiff ℝ 2 (pd i (pd j g)) := fun i j =>
    QuadGradForward3D.contDiff_pd (n := 2) (hd1 j) i
  have hds1 : ∀ j, tsupport (pd j g) ⊆ cubeK a := fun j => (tsupport_pd_subset g j).trans hs
  have hds : ∀ i j, tsupport (pd i (pd j g)) ⊆ cubeK a := fun i j =>
    (tsupport_pd_subset _ i).trans (hds1 j)
  have h2 : ∀ i j, HasSum (fun k => ‖cf (lap (pd i (pd j g))) k‖ ^ 2)
      (((2 * π) ^ 3)⁻¹ * ∫ x, (lap (pd i (pd j g)) x) ^ 2) := fun i j =>
    hasSum_norm_cf_sq ha (continuous_lap_of_contDiff (hd i j))
      (nearFace_of_tsupport ha.le ((tsupport_lap_subset _).trans (hds i j)))
  have hlap : ∀ i j k, ‖cf (lap (pd i (pd j g))) k‖ ^ 2 =
      kn k ^ 4 * ((k i : ℝ)) ^ 2 * ((k j : ℝ)) ^ 2 * ‖cf g k‖ ^ 2 := fun i j k => by
    rw [cf_lap (hd i j) (hasCompactSupport_of_cubeK (hds i j)),
      QuasiTensorForward3D.cf_pd ((hd1 j).of_le (by norm_num))
        (hasCompactSupport_of_cubeK (hds1 j)) i,
      QuasiTensorForward3D.cf_pd (hg.of_le (by norm_num)) hgc j]
    simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_I,
      Complex.norm_intCast, Real.norm_eq_abs, one_mul, abs_of_nonneg (kn_nonneg' k)]
    rw [← sq_abs (k i : ℝ), ← sq_abs (k j : ℝ)]
    ring
  have hsum8 : ∀ k, ∑ i, ∑ j, ‖cf (lap (pd i (pd j g))) k‖ ^ 2 = kn k ^ 8 * ‖cf g k‖ ^ 2 :=
    fun k => by
      rw [show kn k ^ 8 = kn k ^ 4 * kn k ^ 2 * kn k ^ 2 by ring, kn_sq']
      simp only [hlap, Fin.sum_univ_three]
      ring
  set N := ⌈T⌉₊
  have hB0 : ∀ k, kn k < T → ‖cf g k‖ ^ 2 ≤ B ^ 2 := fun k hk =>
    pow_le_pow_left₀ (norm_nonneg _) (hB k hk) 2
  have hpt : ∀ k, ‖cf g k‖ ^ 2 ≤ (if k ∈ boxF N then B ^ 2 else 0) +
      (T ^ 8)⁻¹ * ∑ i, ∑ j, ‖cf (lap (pd i (pd j g))) k‖ ^ 2 := fun k => by
    rw [hsum8]
    by_cases hk : kn k < T
    · have : 0 ≤ (T ^ 8)⁻¹ * (kn k ^ 8 * ‖cf g k‖ ^ 2) := by positivity
      split_ifs with hm
      · linarith [hB0 k hk]
      · exact absurd (mem_boxF_of_kn_lt hk) hm
    · push Not at hk
      have h8 : T ^ 8 ≤ kn k ^ 8 := pow_le_pow_left₀ hT.le hk 8
      have : ‖cf g k‖ ^ 2 ≤ (T ^ 8)⁻¹ * (kn k ^ 8 * ‖cf g k‖ ^ 2) := by
        have hT8 : 0 < T ^ 8 := by positivity
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (sq_nonneg _) ?_
        rw [inv_mul_eq_div, one_le_div hT8]; exact h8
      split_ifs <;> [have : (0 : ℝ) ≤ B ^ 2 := sq_nonneg _; skip] <;> linarith
  have hF : HasSum (fun k => if k ∈ boxF N then B ^ 2 else 0) (∑ k ∈ boxF N, B ^ 2) := by
    have : HasSum (fun k => if k ∈ boxF N then B ^ 2 else 0)
        (∑ k ∈ boxF N, if k ∈ boxF N then B ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by simp [hk]
    convert this using 1
    exact (Finset.sum_congr rfl fun k hk => by simp [hk]).symm
  have hS : HasSum (fun k => ∑ i, ∑ j, ‖cf (lap (pd i (pd j g))) k‖ ^ 2)
      (∑ i, ∑ j, ((2 * π) ^ 3)⁻¹ * ∫ x, (lap (pd i (pd j g)) x) ^ 2) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => h2 i j
  have := hasSum_le hpt h1 (hF.add (hS.mul_left (T ^ 8)⁻¹))
  rw [Finset.sum_const, nsmul_eq_mul, card_boxF] at this
  exact this

/-! ### The coefficient difference -/

lemma pd_sub' {f₁ f₂ : R3 → ℝ} (h₁ : Differentiable ℝ f₁) (h₂ : Differentiable ℝ f₂)
    (j : Fin 3) : pd j (fun x => f₁ x - f₂ x) = fun x => pd j f₁ x - pd j f₂ x := by
  have e : (fun x => f₁ x - f₂ x) = fun x => 1 * f₁ x + (-1) * f₂ x := by funext x; ring
  rw [e, pd_lin h₁ h₂]
  funext x; ring

lemma entryOK_pd_pd {a M : ℝ} {q : R3 → ℝ} (hq : KClass a M q) (i j : Fin 3) :
    EntryOK a M (pd i (pd j q)) :=
  ⟨QuadGradForward3D.contDiff_pd (n := 2) (QuadGradForward3D.contDiff_pd (n := 3) hq.1 j) i,
    ((tsupport_pd_subset _ i).trans (tsupport_pd_subset q j)).trans hq.2.1, hq.2.2.2.2 i j⟩

/-- `d = q − q′` is `C⁴`, supported in `K`, and `Σᵢⱼ‖Δ∂ᵢ∂ⱼd‖² ≤ 36M²`. -/
lemma kClass_diff {a M : ℝ} (ha : 0 < a) {q q' : R3 → ℝ} (hq : KClass a M q)
    (hq' : KClass a M q') :
    ContDiff ℝ 4 (fun x => q x - q' x) ∧ tsupport (fun x => q x - q' x) ⊆ cubeK a ∧
      ∑ i, ∑ j, ∫ x, lap (pd i (pd j (fun x => q x - q' x))) x ^ 2 ≤ 36 * M ^ 2 := by
  have hdj : ∀ j, pd j (fun x => q x - q' x) = fun x => pd j q x - pd j q' x := fun j =>
    pd_sub' (hq.1.differentiable (by norm_num)) (hq'.1.differentiable (by norm_num)) j
  have hdij : ∀ i j, pd i (pd j (fun x => q x - q' x)) =
      fun x => pd i (pd j q) x - pd i (pd j q') x := fun i j => by
    rw [hdj j]
    exact pd_sub' ((QuadGradForward3D.contDiff_pd (n := 3) hq.1 j).differentiable
      (by norm_num)) ((QuadGradForward3D.contDiff_pd (n := 3) hq'.1 j).differentiable
      (by norm_num)) i
  refine ⟨hq.1.sub hq'.1, (tsupport_sub q q').trans (union_subset hq.2.1 hq'.2.1), ?_⟩
  have h : ∀ i j, ∫ x, lap (pd i (pd j (fun x => q x - q' x))) x ^ 2 ≤ 4 * M ^ 2 :=
    fun i j => by
      rw [hdij i j]
      exact (diff_entry ha (entryOK_pd_pd hq i j) (entryOK_pd_pd hq' i j)).2.2.1
  calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 4 * M ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = 36 * M ^ 2 := by simp; ring

/-! ### From the four-linear form to a Fourier coefficient -/

lemma continuous_dotC {f g : R3 → Fin 3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => dotC (f x) (g x) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

lemma IK_sub {q q' : R3 → ℝ} (hq : Continuous q) (hq' : Continuous q') {Ea Eb Ec E0 : VF}
    (ha : Continuous Ea) (hb : Continuous Eb) (hc : Continuous Ec) (h0 : Continuous E0) :
    IK (fun x => q x - q' x) Ea Eb Ec E0 = IK q Ea Eb Ec E0 - IK q' Ea Eb Ec E0 := by
  set F : R3 → ℂ := fun x => dotC (Ea x) (conjV (Eb x)) * dotC (Ec x) (E0 x) +
    dotC (Ec x) (conjV (Eb x)) * dotC (Ea x) (E0 x) with hFdef
  have hbc : Continuous fun x => conjV (Eb x) :=
    continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp hb)
  have hF : Continuous F :=
    ((continuous_dotC ha hbc).mul (continuous_dotC hc h0)).add
      ((continuous_dotC hc hbc).mul (continuous_dotC ha h0))
  have hK : IsCompact cubeQc := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : cubeQ ⊆ cubeQc := fun x hx i _ => Ioo_subset_Icc_self (hx i (mem_univ i))
  have hi : ∀ g : R3 → ℝ, Continuous g → IntegrableOn (fun x => (g x : ℂ) * F x) cubeQ :=
    fun g hg => (ContinuousOn.integrableOn_compact hK
      ((Complex.continuous_ofReal.comp hg).mul hF).continuousOn).mono_set hsub
  have e : ∀ g : R3 → ℝ, IK g Ea Eb Ec E0 = ∫ x in cubeQ, (g x : ℂ) * F x := fun g => rfl
  rw [e, e, e, ← integral_sub (hi q hq) (hi q' hq')]
  congr 1; funext x; push_cast; ring

lemma cf_eq_int {a : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hs : tsupport g ⊆ cubeK a) (k : Z3) :
    cf g k = (1 / (2 * π) ^ 3 : ℂ) * ∫ x in cubeQ, (g x : ℂ) *
      Complex.exp (-(Complex.I * ∑ i, ((zR k i : ℝ) : ℂ) * (x i : ℂ))) := by
  rw [cf_eq_FQz ha hs, FQz]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [eZ_phase]
  congr 2
  push_cast
  ring


/-- One Fourier coefficient of `d = q − q′` below `T`, through Lemma S and a bound on
`|I_q − I_{q′}|` for fields of the sizes of Lemma X_K. -/
lemma norm_cf_diff_le {a k T m W : ℝ} (ha : 0 < a) (hk0 : 0 ≤ k) (hT : 0 ≤ T)
    {q q' : R3 → ℝ} (hq : Continuous q) (hq' : Continuous q')
    (hds : tsupport (fun x => q x - q' x) ⊆ cubeK a)
    (hmW : Real.exp (π * (3 * ((T + 1) + k))) * (1 + 3 * ((T + 1) + k)) ^ 4 ≤ m)
    (hI : ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec →
      IsMaxData k E0 → C4LeV Ea m → C4LeV Eb m → C4LeV Ec m →
      C4LeV E0 (Real.exp (π * (3 * (0 + k))) * (1 + 3 * (0 + k)) ^ 4) →
      ‖IK q Ea Eb Ec E0 - IK q' Ea Eb Ec E0‖ ≤ W)
    (kk : Z3) (hkk : kn kk < T) :
    ‖cf (fun x => q x - q' x) kk‖ ≤ ((2 * π) ^ 3)⁻¹ * (7 / 6) * W := by
  obtain ⟨ζa, ζb, ζc, ζ0, pa, pb, pc, p0, hEa, hEb, hEc, hE0, -, hpa, hpb, hpc, hp0, hza,
    hzb, hzc, hz0, -, hS⟩ := lemmaS k (zR kk)
  have hr0 : 0 ≤ QuadGradForward3D.eNorm (zR kk) := Real.sqrt_nonneg _
  have hr : QuadGradForward3D.eNorm (zR kk) ≤ T := by rw [eNorm_zR]; exact hkk.le
  have hsq : 2 * (QuadGradForward3D.eNorm (zR kk) + 1) ^ 2 + k ^ 2 ≤
      2 * (T + 1) ^ 2 + k ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ QuadGradForward3D.eNorm (zR kk) + 1)
      (by linarith : QuadGradForward3D.eNorm (zR kk) + 1 ≤ T + 1) 2
    linarith
  have hT1' : 0 ≤ T + 1 := by linarith
  have ca : C4LeV (planeWave ζa pa) m :=
    c4LeV_mono (c4LeV_planeWave_of hT1' hk0 hpa (by rw [hza]; exact hsq)) hmW
  have cb : C4LeV (planeWave ζb pb) m :=
    c4LeV_mono (c4LeV_planeWave_of hT1' hk0 hpb (by rw [hzb]; nlinarith)) hmW
  have cc : C4LeV (planeWave ζc pc) m :=
    c4LeV_mono (c4LeV_planeWave_of hT1' hk0 hpc (by rw [hzc]; exact hsq)) hmW
  have c0 := c4LeV_planeWave_of le_rfl hk0 hp0 (by rw [hz0]; norm_num)
  have hW := hI _ _ _ _ hEa hEb hEc hE0 ca cb cc c0
  have hlin := IK_sub hq hq' hEa.1.continuous hEb.1.continuous hEc.1.continuous
    hE0.1.continuous
  have h76 := hS (fun x => q x - q' x)
  rw [hlin] at h76
  have hn : ‖(1 / (2 * π) ^ 3 : ℂ)‖ = ((2 * π) ^ 3)⁻¹ := by
    rw [norm_div, norm_one, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  rw [cf_eq_int ha hds, norm_mul, hn, mul_assoc]
  gcongr
  exact h76.trans (by gcongr)

/-! ### The choice of `T` (`κ = 8π`) -/

/-- **Numerics.** With `ε = e^{−8πT}` and `m = A(1+T)⁴e^{3πT}` (the size of the two complex
waves): for `T` large the low-frequency part is `≤ T⁻⁸` and `3εm ≤ ρ`. -/
lemma numericK {E B0 A ρ : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B0) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (7 / 6) *
        (Real.exp (-(8 * π * T)) ^ 2 * E *
          (1 + (3 * (A * (1 + T) ^ 4 * Real.exp (3 * π * T))) ^ 5) * B0)) ^ 2 ≤ 1 / T ^ 8 ∧
      3 * Real.exp (-(8 * π * T)) * (A * (1 + T) ^ 4 * Real.exp (3 * π * T)) ≤ ρ := by
  set K := 1 + (3 * A) ^ 5 with hK
  have hK0 : 0 ≤ K := by positivity
  set c := ((2 * π) ^ 3)⁻¹ * (7 / 6) * E * K * B0 with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨T₁, hT₁, h₁⟩ := exists_T0 ((2 * π) ^ 3 * c ^ 2 * 27) 51
  obtain ⟨T₂, -, h₂⟩ := exists_T0 (3 * A / ρ) 4
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), fun T hT => ?_⟩
  have hT0 : 1 ≤ T := hT₁.trans ((le_max_left _ _).trans hT)
  have hTpos : 0 < T := by linarith
  have hpi := Real.pi_gt_three
  set P := 1 + T with hP
  have hP1 : 1 ≤ P := by linarith
  set X := Real.exp (3 * π * T) with hX
  set ε := Real.exp (-(8 * π * T)) with hε
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hεX : ε * X ≤ Real.exp (-T) := by
    rw [hε, hX, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  constructor
  · have hm5 : 1 + (3 * (A * P ^ 4 * X)) ^ 5 ≤ K * (P ^ 20 * X ^ 5) := by
      have h1 : 1 ≤ P ^ 20 * X ^ 5 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hX1)
      have e : (3 * (A * P ^ 4 * X)) ^ 5 = (3 * A) ^ 5 * (P ^ 20 * X ^ 5) := by ring
      have h3 : 0 ≤ (3 * A) ^ 5 := by positivity
      rw [e, hK]; nlinarith
    have hεX5 : ε ^ 2 * X ^ 5 ≤ Real.exp (-T) := by
      have : ε ^ 2 * X ^ 5 = Real.exp (-(π * T)) := by
        rw [hε, hX, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [this]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hin0 : 0 ≤ ((2 * π) ^ 3)⁻¹ * (7 / 6) *
        (ε ^ 2 * E * (1 + (3 * (A * P ^ 4 * X)) ^ 5) * B0) := by positivity
    have hin : ((2 * π) ^ 3)⁻¹ * (7 / 6) * (ε ^ 2 * E * (1 + (3 * (A * P ^ 4 * X)) ^ 5) * B0)
        ≤ c * P ^ 20 * Real.exp (-T) := by
      calc _ ≤ ((2 * π) ^ 3)⁻¹ * (7 / 6) * (ε ^ 2 * E * (K * (P ^ 20 * X ^ 5)) * B0) := by
            gcongr
        _ = c * P ^ 20 * (ε ^ 2 * X ^ 5) := by rw [hc]; ring
        _ ≤ c * P ^ 20 * Real.exp (-T) := by gcongr
    have hsq := pow_le_pow_left₀ hin0 hin 2
    have hpoly : (2 * T + 3) ^ 3 * T ^ 8 ≤ 27 * P ^ 11 := by
      have h1 : 2 * T + 3 ≤ 3 * P := by linarith
      have h2 : T ≤ P := by linarith
      calc (2 * T + 3) ^ 3 * T ^ 8 ≤ (3 * P) ^ 3 * P ^ 8 := by gcongr
        _ = 27 * P ^ 11 := by ring
    have hee : Real.exp (-T) ^ 2 ≤ Real.exp (-T) := by
      rw [sq]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
    have hmain := h₁ T ((le_max_left _ _).trans hT)
    rw [le_div_iff₀ (by positivity)]
    calc (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (7 / 6) *
          (ε ^ 2 * E * (1 + (3 * (A * P ^ 4 * X)) ^ 5) * B0)) ^ 2 * T ^ 8
        ≤ (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (c * P ^ 20 * Real.exp (-T)) ^ 2 * T ^ 8 := by
          gcongr
      _ = (2 * π) ^ 3 * c ^ 2 * ((2 * T + 3) ^ 3 * T ^ 8) * P ^ 40 * Real.exp (-T) ^ 2 := by
          ring
      _ ≤ (2 * π) ^ 3 * c ^ 2 * (27 * P ^ 11) * P ^ 40 * Real.exp (-T) := by gcongr
      _ = (2 * π) ^ 3 * c ^ 2 * 27 * P ^ 51 * Real.exp (-T) := by ring
      _ ≤ 1 := hmain
  · have hmain := h₂ T ((le_max_right _ _).trans hT)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hρ] at hmain
    calc 3 * ε * (A * P ^ 4 * X) = 3 * A * P ^ 4 * (ε * X) := by ring
      _ ≤ 3 * A * P ^ 4 * Real.exp (-T) := by gcongr
      _ ≤ ρ := hmain

/-! ### The named input: Lemma P_K -/

/-- **Lemma P_K** (`PAPER_STEP.md` §4), the one input of the assembly, in `C⁴` sizes and with
`ε = δ^{1/5}` written as `ε⁵ = δ`: there are a uniqueness radius `r₁`, a smallness `ρ₁` and a
constant `E` (depending on `a, M, k` only) such that, for data `δ`-close in the sense of
`KDataClose` and Maxwell fields `E_a, E_b, E_c` of `C⁴` size `≤ m`, `E₀` of size `≤ B`,
`3εm ≤ min ρ₀ ρ₁` gives `|I_q − I_{q′}| ≤ ε²E(1 + (3m)⁵)B`.
In the paper it follows from the 64-phase average (`phase_avg_IK`), the Green identity
(`norm_greenK_data_le_of_maxData`), uniqueness of small solutions (R2 Part C) and the
third-order expansion (Lemma E_K). **It is not proved here.** -/
def KerrPKInput (a M k : ℝ) : Prop :=
  ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧
    ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
    ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
    ∀ δ : ℝ, 0 < δ → KDataClose k ρ₀ r₀ δ q q' →
    ∀ ε : ℝ, 0 < ε → ε ^ 5 = δ →
    ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec → IsMaxData k E0 →
    ∀ m B : ℝ, C4LeV Ea m → C4LeV Eb m → C4LeV Ec m → C4LeV E0 B →
      3 * ε * m ≤ ρ₀ → 3 * ε * m ≤ ρ₁ →
      ‖IK q Ea Eb Ec E0 - IK q' Ea Eb Ec E0‖ ≤ ε ^ 2 * E * (1 + (3 * m) ^ 5) * B

/-! ### The assembly -/


/-- **Theorem K from Lemma P_K**, for one `(a, M, k)`: `C = √(1+36M²)(40π)⁴`, which depends on
`M` only; `T = log(1/δ)/(40π)`; `δ₀` exists but is not explicit. -/
theorem kerrStab_of_PK {a M k : ℝ} (ha : 0 < a) (hk : 0 < k) (hPK : KerrPKInput a M k) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → KDataClose k ρ₀ r₀ δ q q' →
          √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤
            √(1 + 36 * M ^ 2) * (40 * π) ^ 4 * Real.log (1 / δ) ^ (-4 : ℝ) := by
  obtain ⟨r₁, hr₁, ρ₁, hρ₁, E, hE, hP⟩ := hPK
  have hpi := Real.pi_pos
  have hL0 : 0 < √(1 + 36 * M ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨r₁, hr₁, ?_⟩
  intro ρ₀ r₀ hρ₀ hr₀ hρ₀1 hr₀1
  have hk0 := hk.le
  set A := Real.exp (3 * π * (1 + k)) * (4 + 3 * k) ^ 4 with hAdef
  set B0 := Real.exp (π * (3 * (0 + k))) * (1 + 3 * (0 + k)) ^ 4 with hB0def
  have hA : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B0 := by positivity
  obtain ⟨T₀, hT₀1, hT₀⟩ := numericK hE hB0 hA (lt_min hρ₀ hρ₁)
  have h40 : 0 < 40 * π * T₀ := by positivity
  refine ⟨Real.exp (-(40 * π * T₀)), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith only [h40]), ?_⟩
  intro q q' hq hq' δ hδ hδ₀ hD
  obtain ⟨hd4, hds, hd36⟩ := kClass_diff ha hq hq'
  set T := Real.log (1 / δ) / (40 * π) with hTdef
  have hlog : 40 * π * T₀ ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, le_neg]
    calc Real.log δ ≤ Real.log (Real.exp (-(40 * π * T₀))) := Real.log_le_log hδ hδ₀
      _ = -(40 * π * T₀) := Real.log_exp _
  have hTT₀ : T₀ ≤ T := by rw [hTdef, le_div_iff₀ (by positivity)]; linarith only [hlog]
  have hT1 : 1 ≤ T := hT₀1.trans hTT₀
  have hT0 : 0 < T := by linarith only [hT1]
  obtain ⟨hnum, hsm⟩ := hT₀ T hTT₀
  set ε := Real.exp (-(8 * π * T)) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε5 : ε ^ 5 = δ := by
    rw [hεdef, ← Real.exp_nat_mul]
    have : ((5 : ℕ) : ℝ) * -(8 * π * T) = -Real.log (1 / δ) := by
      rw [hTdef]; field_simp; push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]; simp
  set m := A * (1 + T) ^ 4 * Real.exp (3 * π * T) with hmdef
  have hmW : Real.exp (π * (3 * ((T + 1) + k))) * (1 + 3 * ((T + 1) + k)) ^ 4 ≤ m := by
    have e : Real.exp (π * (3 * ((T + 1) + k))) =
        Real.exp (3 * π * (1 + k)) * Real.exp (3 * π * T) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 1 + 3 * ((T + 1) + k) ≤ (4 + 3 * k) * (1 + T) := by
      linarith only [mul_nonneg hk0 hT0.le, hT0]
    rw [e, hmdef, hAdef]
    calc Real.exp (3 * π * (1 + k)) * Real.exp (3 * π * T) * (1 + 3 * ((T + 1) + k)) ^ 4
        ≤ Real.exp (3 * π * (1 + k)) * Real.exp (3 * π * T) * ((4 + 3 * k) * (1 + T)) ^ 4 := by
          gcongr
      _ = _ := by ring
  have hsm0 : 3 * ε * m ≤ ρ₀ := hsm.trans (min_le_left _ _)
  have hsm1 : 3 * ε * m ≤ ρ₁ := hsm.trans (min_le_right _ _)
  set W := ε ^ 2 * E * (1 + (3 * m) ^ 5) * B0 with hWdef
  have hcf : ∀ kk : Z3, kn kk < T →
      ‖cf (fun x => q x - q' x) kk‖ ≤ ((2 * π) ^ 3)⁻¹ * (7 / 6) * W :=
    norm_cf_diff_le ha hk0 hT0.le hq.1.continuous hq'.1.continuous hds hmW
      fun Ea Eb Ec E0 hEa hEb hEc hE0 ca cb cc c0 =>
        hP ρ₀ r₀ hρ₀ hr₀ hρ₀1 hr₀1 q q' hq hq' δ hδ hD ε hε0 hε5 Ea Eb Ec E0 hEa hEb hEc
          hE0 m B0 ca cb cc c0 hsm0 hsm1
  clear hP hD
  have hP8 := parseval_split8 ha hd4 hds hT0 hcf
  simp only [← Finset.mul_sum] at hP8
  have hπ3 : 0 < (2 * π) ^ 3 := by positivity
  have hceil : (2 * (⌈T⌉₊ : ℝ) + 1) ^ 3 ≤ (2 * T + 3) ^ 3 := by
    have := Nat.ceil_lt_add_one hT0.le
    exact pow_le_pow_left₀ (by positivity) (by linarith only [this]) 3
  have hT8 : 0 < T ^ 8 := by positivity
  have hP2 : ((2 * π) ^ 3)⁻¹ * ∫ x, (q x - q' x) ^ 2 ≤
      (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (7 / 6) * W) ^ 2 +
        (T ^ 8)⁻¹ * (((2 * π) ^ 3)⁻¹ * (36 * M ^ 2)) := by
    refine hP8.trans (add_le_add (by gcongr) ?_)
    gcongr
  have hmul := mul_le_mul_of_nonneg_left hP2 hπ3.le
  rw [← mul_assoc, mul_inv_cancel₀ hπ3.ne', one_mul] at hmul
  have hfull : ∫ x, (q x - q' x) ^ 2 ≤ (1 + 36 * M ^ 2) / T ^ 8 := by
    calc ∫ x, (q x - q' x) ^ 2 ≤ (2 * π) ^ 3 * ((2 * T + 3) ^ 3 *
          (((2 * π) ^ 3)⁻¹ * (7 / 6) * W) ^ 2 +
          (T ^ 8)⁻¹ * (((2 * π) ^ 3)⁻¹ * (36 * M ^ 2))) := hmul
      _ = (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (7 / 6) * W) ^ 2 +
          36 * M ^ 2 / T ^ 8 := by field_simp
      _ ≤ 1 / T ^ 8 + 36 * M ^ 2 / T ^ 8 := by gcongr
      _ = (1 + 36 * M ^ 2) / T ^ 8 := by ring
  have hQ : ∫ x in cubeQ, (q x - q' x) ^ 2 = ∫ x, (q x - q' x) ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : (fun x => q x - q' x) x = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun x => q x - q' x)
        fun h => hx (cubeK_subset_cubeQ ha (hds h))
    simp only at this
    rw [this]; ring
  have hT4 : 0 < T ^ 4 := by positivity
  have hsqrt : √((1 + 36 * M ^ 2) / T ^ 8) = √(1 + 36 * M ^ 2) / T ^ 4 := by
    rw [Real.sqrt_div' _ (by positivity), show T ^ 8 = (T ^ 4) ^ 2 by ring,
      Real.sqrt_sq hT4.le]
  have hlogpos : 0 < Real.log (1 / δ) := by linarith only [hlog, h40]
  have hTdef4 : T ^ 4 = Real.log (1 / δ) ^ 4 / (40 * π) ^ 4 := by
    rw [hTdef, div_pow]
  have hrp : Real.log (1 / δ) ^ (-4 : ℝ) = 1 / Real.log (1 / δ) ^ 4 := by
    rw [Real.rpow_neg hlogpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_eq_one_div]
  calc √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤ √((1 + 36 * M ^ 2) / T ^ 8) := by
        rw [hQ]; exact Real.sqrt_le_sqrt hfull
    _ = √(1 + 36 * M ^ 2) / T ^ 4 := hsqrt
    _ = √(1 + 36 * M ^ 2) * (40 * π) ^ 4 * Real.log (1 / δ) ^ (-4 : ℝ) := by
        rw [hrp, hTdef4]; field_simp

/-- **Theorem K, conditional on Lemma P_K** (`KerrPKInput`) at every admissible `(a, M, k)`.
This is NOT a proof of `KerrStabThmK`: it holds once `KerrPKInput` is discharged. -/
theorem kerrStabThmK_of_PK (h : ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ,
    0 < k → (∃ m : ℤ, k ^ 2 = m + 1 / 2) → KerrPKInput a M k) : KerrStabThmK := by
  intro a ha ha2 M hM k hk hk2
  obtain ⟨r₁, hr₁, H⟩ := kerrStab_of_PK (M := M) ha hk (h a ha ha2 M hM k hk hk2)
  exact ⟨√(1 + 36 * M ^ 2) * (40 * π) ^ 4, by positivity, r₁, hr₁, H⟩

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
