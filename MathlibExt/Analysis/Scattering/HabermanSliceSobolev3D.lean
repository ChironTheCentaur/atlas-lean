/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLpchiaL13D

/-!
# Haberman's Lemma lpchia: the slice Sobolev embedding (T2)

Haberman, arXiv 1512.01580, Lemma lpchia (the `G`-factor). For `0 < σ < σ'`, `σ < 1` and
`r = 2/(1−σ)`, `slice_sobolev` gives one constant `C < ∞` such that every continuous integrable
`g : ℝ³ → ℂ` with integrable Fourier transform obeys
`‖g‖_{L²_{e₃}L^r_{e₁₂}} ≤ C (∫ (1 + ξ₁² + ξ₂²)^{σ'} |𝓕 g|²)^{1/2}`; `slice_sobolev_frame` is the
same in every frame `V` (frequencies along `V e₁`, `V e₂`).

Route: a Littlewood–Paley decomposition in `ξ₁` and `ξ₂` separately (`piece`, with the fattening
built in, `enorm_le_tsum_piece`), the dual box Bernstein bound `L² → L^r` on slices
(`mixLpq_planeConv_le`), Plancherel on the fattened piece, countable Minkowski for the mixed norm
(`mixLpq_le_tsum`), and a geometric sum, which is where `σ' > σ` is spent. No Hausdorff–Young.
-/

@[expose] public noncomputable section

open MeasureTheory Real FourierTransform
open scoped ENNReal ContDiff

namespace MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D

open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.HabermanLpchiaL13D

section Mink
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem lintegral_finsetSum_rpow_le {p : ℝ} (hp : 1 ≤ p) {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ n, AEMeasurable (F n) μ) (N : ℕ) :
    (∫⁻ x, (∑ n ∈ Finset.range N, F n x) ^ p ∂μ) ^ (1 / p) ≤
      ∑ n ∈ Finset.range N, (∫⁻ x, F n x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  induction N with
  | zero =>
    simp [ENNReal.zero_rpow_of_pos hp0, hp0]
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    have hs : AEMeasurable (fun x => ∑ n ∈ Finset.range N, F n x) μ :=
      Finset.aemeasurable_fun_sum _ fun n _ => hF n
    calc (∫⁻ x, (∑ n ∈ Finset.range N, F n x + F N x) ^ p ∂μ) ^ (1 / p)
        = (∫⁻ x, ((fun x => ∑ n ∈ Finset.range N, F n x) + F N) x ^ p ∂μ) ^ (1 / p) := rfl
      _ ≤ _ := ENNReal.lintegral_Lp_add_le hs (hF N) hp
      _ ≤ _ := by gcongr

/-- **Countable Minkowski** for `ℝ≥0∞`-valued functions. -/
theorem lintegral_tsum_rpow_le {p : ℝ} (hp : 1 ≤ p) {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ n, AEMeasurable (F n) μ) :
    (∫⁻ x, (∑' n, F n x) ^ p ∂μ) ^ (1 / p) ≤ ∑' n, (∫⁻ x, F n x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h1 : ∀ x, (∑' n, F n x) ^ p = ⨆ N, (∑ n ∈ Finset.range N, F n x) ^ p := fun x => by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp0]
  have hmono : ∀ x, Monotone fun N => (∑ n ∈ Finset.range N, F n x) ^ p := fun x a b hab =>
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) hp0.le
  simp_rw [h1]
  rw [lintegral_iSup' (fun N => (Finset.aemeasurable_fun_sum _ fun n _ => hF n).pow_const p)
    (Filter.Eventually.of_forall hmono), ENNReal.iSup_rpow_of_pos (one_div_pos.2 hp0)]
  refine iSup_le fun N => (lintegral_finsetSum_rpow_le hp hF N).trans ?_
  exact sum_le_tsum _


variable {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']

/-- **Countable Minkowski for slices**. -/
theorem sliceP_rpow_le_tsum {q : ℝ} (hq : 1 ≤ q) {g : R3 → E} {f : ℕ → R3 → E'}
    (hf : ∀ n, Measurable fun x => ‖f n x‖ₑ) (hg : ∀ x, ‖g x‖ₑ ≤ ∑' n, ‖f n x‖ₑ) (x : R3) :
    sliceP q g x ^ (1 / q) ≤ ∑' n, sliceP q (f n) x ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hm : ∀ n, Measurable fun y : ℝ × ℝ => ‖f n (x - pl y)‖ₑ := fun n =>
    (hf n).comp (measurable_const.sub measurable_pl)
  calc sliceP q g x ^ (1 / q) ≤ (∫⁻ y, (∑' n, ‖f n (x - pl y)‖ₑ) ^ q) ^ (1 / q) := by
        unfold sliceP
        gcongr with y
        exact hg _
    _ ≤ _ := lintegral_tsum_rpow_le hq fun n => (hm n).aemeasurable

/-- **Countable Minkowski for the mixed norm** `L^p_{e₃} L^q_{e₁₂}`. -/
theorem mixLpq_le_tsum {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {g : R3 → E} {f : ℕ → R3 → E'}
    (hf : ∀ n, Measurable fun x => ‖f n x‖ₑ) (hg : ∀ x, ‖g x‖ₑ ≤ ∑' n, ‖f n x‖ₑ) :
    mixLpq p q g ≤ ∑' n, mixLpq p q (f n) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hsplit : ∀ (G : R3 → E') (h : ℝ),
      sliceP q G (hgt h) ^ (p / q) = (sliceP q G (hgt h) ^ (1 / q)) ^ p := fun G h => by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  have hsplit' : ∀ h : ℝ,
      sliceP q g (hgt h) ^ (p / q) = (sliceP q g (hgt h) ^ (1 / q)) ^ p := fun h => by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  unfold mixLpq
  simp_rw [hsplit', hsplit]
  calc (∫⁻ h, (sliceP q g (hgt h) ^ (1 / q)) ^ p) ^ (1 / p)
      ≤ (∫⁻ h, (∑' n, sliceP q (f n) (hgt h) ^ (1 / q)) ^ p) ^ (1 / p) := by
        gcongr with h
        exact sliceP_rpow_le_tsum hq hf hg _
    _ ≤ _ := lintegral_tsum_rpow_le hp fun n =>
        ((measurable_sliceP_hgt (hf n)).pow_const _).aemeasurable


/-- **dual plane Bernstein on slices** (`L² → L^r`, `r ≥ 2`). -/
theorem sliceP_rpow_planeConv_le {r : ℝ} (hr : 2 ≤ r) {K : ℝ × ℝ → ℂ} {f : R3 → ℂ}
    (hK : Measurable K) (hf : Measurable f) (x : R3) :
    sliceP r (planeConv K f) x ≤
      ((∫⁻ y, ‖K y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (r - 2) * (∫⁻ y, ‖K y‖ₑ) ^ (2 : ℝ) *
        (sliceP 2 f x ^ (1 / 2 : ℝ)) ^ r := by
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hKe : Measurable fun y => ‖K y‖ₑ := hK.eNorm
  have hfe : Measurable fun x => ‖f x‖ₑ := hf.eNorm
  set K2 := (∫⁻ y, ‖K y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  set K1 := ∫⁻ y, ‖K y‖ₑ
  set S := sliceP 2 f x ^ (1 / 2 : ℝ)
  have hS2 : sliceP 2 f x = S ^ (2 : ℝ) := by
    simp only [S]; rw [← ENNReal.rpow_mul]; norm_num
  have hc : Measurable fun z : ℝ × ℝ => ‖planeConv K f (x - pl z)‖ₑ ^ (2 : ℝ) :=
    ((measurable_planeConv hK hf).eNorm.comp (measurable_const.sub measurable_pl)).pow_const _
  have hpt : ∀ z, ‖planeConv K f (x - pl z)‖ₑ ^ r ≤
      (K2 * S) ^ (r - 2) * ‖planeConv K f (x - pl z)‖ₑ ^ (2 : ℝ) := by
    intro z
    calc ‖planeConv K f (x - pl z)‖ₑ ^ r
        = ‖planeConv K f (x - pl z)‖ₑ ^ (r - 2) * ‖planeConv K f (x - pl z)‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]; norm_num
      _ ≤ _ := by gcongr; exact enorm_planeConv_sub_le h22 hKe hfe x z
  calc sliceP r (planeConv K f) x = ∫⁻ z, ‖planeConv K f (x - pl z)‖ₑ ^ r := rfl
    _ ≤ ∫⁻ z, (K2 * S) ^ (r - 2) * ‖planeConv K f (x - pl z)‖ₑ ^ (2 : ℝ) := lintegral_mono hpt
    _ = (K2 * S) ^ (r - 2) * sliceP 2 (planeConv K f) x := lintegral_const_mul _ hc
    _ ≤ (K2 * S) ^ (r - 2) * (K1 ^ (2 : ℝ) * S ^ (2 : ℝ)) := by
        gcongr; rw [← hS2]; exact sliceP_planeConv_le h22 hKe hfe x
    _ = K2 ^ (r - 2) * K1 ^ (2 : ℝ) * S ^ r := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
        have : S ^ r = S ^ (r - 2) * S ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]; norm_num
        rw [this]; ring


/-- **dual box Bernstein** in the mixed norm:
`‖K ⋆ f‖_{L²_{e₃}L^r_{e₁₂}} ≤ ‖K‖₂^{1-2/r}‖K‖₁^{2/r}‖f‖₂`. -/
theorem mixLpq_planeConv_le {r : ℝ} (hr : 2 ≤ r) {K : ℝ × ℝ → ℂ} {f : R3 → ℂ}
    (hK : Measurable K) (hf : Measurable f) :
    mixLpq 2 r (planeConv K f) ≤
      (((∫⁻ y, ‖K y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (r - 2) * (∫⁻ y, ‖K y‖ₑ) ^ (2 : ℝ)) ^ (1 / r) *
        (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hr0 : 0 < r := by linarith
  set C := ((∫⁻ y, ‖K y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (r - 2) * (∫⁻ y, ‖K y‖ₑ) ^ (2 : ℝ)
  have hpt : ∀ h : ℝ, sliceP r (planeConv K f) (hgt h) ^ (2 / r) ≤
      C ^ (2 / r) * sliceP 2 f (hgt h) := fun h => by
    calc sliceP r (planeConv K f) (hgt h) ^ (2 / r)
        ≤ (C * (sliceP 2 f (hgt h) ^ (1 / 2 : ℝ)) ^ r) ^ (2 / r) := by
          gcongr; exact sliceP_rpow_planeConv_le hr hK hf _
      _ = C ^ (2 / r) * sliceP 2 f (hgt h) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          congr 1
          have : 1 / 2 * (r * (2 / r)) = 1 := by field_simp
          rw [this, ENNReal.rpow_one]
  have hfe : Measurable fun x => ‖f x‖ₑ ^ (2 : ℝ) := hf.eNorm.pow_const _
  have hsl : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) = ∫⁻ h, sliceP 2 f (hgt h) := lintegral_eq_slices hfe
  unfold mixLpq
  calc (∫⁻ h, sliceP r (planeConv K f) (hgt h) ^ (2 / r)) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ h, C ^ (2 / r) * sliceP 2 f (hgt h)) ^ (1 / 2 : ℝ) := by
        gcongr with h; exact hpt h
    _ = C ^ (1 / r) * (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [lintegral_const_mul _ (measurable_sliceP_hgt hf.eNorm),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, hsl]
        congr 2; field_simp

end Mink

/-- `a ≤ 1`, `0 ≤ b ≤ 1` give `a b ≤ 1`. -/
theorem mul_le_one' {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-- the smooth bump: `1` on `[-1,1]`, `0` off `(-2,2)`. -/
def phiB (t : ℝ) : ℝ := smoothTransition ((4 - t ^ 2) / 3)

theorem contDiff_phiB : ContDiff ℝ ∞ phiB :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem phiB_nonneg (t : ℝ) : 0 ≤ phiB t := smoothTransition.nonneg _
theorem phiB_le_one (t : ℝ) : phiB t ≤ 1 := smoothTransition.le_one _

theorem phiB_eq_one {t : ℝ} (ht : |t| ≤ 1) : phiB t = 1 := by
  apply smoothTransition.one_of_one_le
  have : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
  linarith

theorem phiB_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : phiB t = 0 := by
  apply smoothTransition.zero_of_nonpos
  have : 4 ≤ t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  linarith

theorem hasCompactSupport_phiB_comp {c : ℝ} (hc : 0 < c) :
    HasCompactSupport fun t => phiB (c * t) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 / c)) fun t ht => ?_
  apply phiB_eq_zero
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
  rw [abs_mul, abs_of_pos hc]
  have := (div_lt_iff₀' hc).1 ht
  linarith

theorem contDiff_phiB_comp (c : ℝ) : ContDiff ℝ ∞ fun t => phiB (c * t) :=
  contDiff_phiB.comp (contDiff_const.mul contDiff_id)


/-- smooth, compactly supported real profile. -/
def IsBumpProfile (b : ℝ → ℝ) : Prop := ContDiff ℝ ∞ b ∧ HasCompactSupport b

theorem isBumpProfile_phiB_comp {c : ℝ} (hc : 0 < c) : IsBumpProfile fun t => phiB (c * t) :=
  ⟨contDiff_phiB_comp c, hasCompactSupport_phiB_comp hc⟩

theorem IsBumpProfile.sub {b b' : ℝ → ℝ} (hb : IsBumpProfile b) (hb' : IsBumpProfile b') :
    IsBumpProfile fun t => b t - b' t :=
  ⟨hb.1.sub hb'.1, hb.2.sub hb'.2⟩

/-- the complex Schwartz map of a bump profile. -/
def IsBumpProfile.toS {b : ℝ → ℝ} (hb : IsBumpProfile b) : SchwartzMap ℝ ℂ :=
  (hb.2.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hb.1)

/-- its inverse Fourier transform, as a Schwartz map. -/
def IsBumpProfile.kerS {b : ℝ → ℝ} (hb : IsBumpProfile b) : SchwartzMap ℝ ℂ := 𝓕⁻ hb.toS

/-- the kernel of a profile: its inverse Fourier transform. -/
def kerOf (b : ℝ → ℝ) : ℝ → ℂ := 𝓕⁻ (fun t => (b t : ℂ))

theorem IsBumpProfile.kerOf_eq {b : ℝ → ℝ} (hb : IsBumpProfile b) :
    kerOf b = ⇑hb.kerS := by
  unfold IsBumpProfile.kerS; rw [SchwartzMap.fourierInv_coe]; rfl

theorem IsBumpProfile.fourier_kerOf {b : ℝ → ℝ} (hb : IsBumpProfile b) (t : ℝ) :
    𝓕 (kerOf b) t = b t := by
  rw [hb.kerOf_eq, ← SchwartzMap.fourier_coe, IsBumpProfile.kerS,
    fourier_fourierInv_eq]; rfl

theorem IsBumpProfile.integrable_kerOf {b : ℝ → ℝ} (hb : IsBumpProfile b) :
    Integrable (kerOf b) := by
  rw [hb.kerOf_eq]; exact hb.kerS.integrable

theorem IsBumpProfile.continuous_kerOf {b : ℝ → ℝ} (hb : IsBumpProfile b) :
    Continuous (kerOf b) := by
  rw [hb.kerOf_eq]; exact hb.kerS.continuous

theorem IsBumpProfile.lintegral_kerOf_ne_top {b : ℝ → ℝ} (hb : IsBumpProfile b) {q : ℝ}
    (hq : 1 ≤ q) : ∫⁻ s, ‖kerOf b s‖ₑ ^ q ≠ ⊤ := by
  rw [hb.kerOf_eq]
  have hm : MemLp (⇑hb.kerS) (ENNReal.ofReal q) volume := hb.kerS.memLp _ _
  have hq0 : 0 < q := by linarith
  have h := hm.eLpNorm_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at h
  exact fun ht => h ((ENNReal.rpow_eq_top_iff_of_pos (by positivity)).2 ht)

/-- dyadic level data: scale, profile, fattened profile. -/
def scl (j : ℕ) : ℝ := if j = 0 then 1 else 2 ^ (j - 1)
def base (j : ℕ) : ℝ → ℝ :=
  if j = 0 then phiB else fun s => phiB ((1 / 2) * s) - phiB s
def baseF (j : ℕ) : ℝ → ℝ :=
  if j = 0 then fun s => phiB ((1 / 2) * s) else fun s => phiB ((1 / 4) * s) - phiB (2 * s)

theorem scl_pos (j : ℕ) : 0 < scl j := by unfold scl; split_ifs <;> positivity

theorem isBumpProfile_base (j : ℕ) : IsBumpProfile (base j) := by
  unfold base; split_ifs
  · simpa using isBumpProfile_phiB_comp one_pos
  · simpa using (isBumpProfile_phiB_comp (c := 1 / 2) (by norm_num)).sub
      (isBumpProfile_phiB_comp one_pos)

theorem isBumpProfile_baseF (j : ℕ) : IsBumpProfile (baseF j) := by
  unfold baseF; split_ifs
  · exact isBumpProfile_phiB_comp (by norm_num)
  · exact (isBumpProfile_phiB_comp (by norm_num)).sub (isBumpProfile_phiB_comp (by norm_num))

/-- the level-`j` symbol and its fattening, as functions of the frequency. -/
def sym (j : ℕ) (t : ℝ) : ℝ := base j (t / scl j)
def symF (j : ℕ) (t : ℝ) : ℝ := baseF j (t / scl j)

theorem sum_sym (N : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (N + 1), sym j t = phiB (t / 2 ^ N) := by
  induction N with
  | zero => simp [sym, base, scl]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [sym, base, scl, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [pow_succ]; ring_nf

theorem symF_eq_one {j : ℕ} {t : ℝ} (h : sym j t ≠ 0) : symF j t = 1 := by
  unfold sym at h; unfold symF
  set s := t / scl j
  unfold base at h; unfold baseF
  split_ifs at h ⊢ with hj
  · have h2 : |s| < 2 := by
      by_contra h4; push Not at h4; exact h (phiB_eq_zero h4)
    exact phiB_eq_one (by rw [abs_mul]; norm_num; linarith)
  · have h1 : |s| < 4 := by
      by_contra h4; push Not at h4; apply h
      change phiB (1 / 2 * s) - phiB s = 0
      rw [phiB_eq_zero (t := 1 / 2 * s) (by rw [abs_mul]; norm_num; linarith),
        phiB_eq_zero (t := s) (by linarith)]; ring
    have h2 : 1 < |s| := by
      by_contra h4; push Not at h4; apply h
      change phiB (1 / 2 * s) - phiB s = 0
      rw [phiB_eq_one (t := 1 / 2 * s) (by rw [abs_mul]; norm_num; linarith),
        phiB_eq_one (t := s) h4]; ring
    change phiB (1 / 4 * s) - phiB (2 * s) = 1
    rw [phiB_eq_one (by rw [abs_mul]; norm_num; linarith),
      phiB_eq_zero (by rw [abs_mul]; norm_num; linarith)]; ring

theorem abs_symF_le_one (j : ℕ) (t : ℝ) : |symF j t| ≤ 1 := by
  unfold symF baseF; split_ifs
  · rw [abs_of_nonneg (phiB_nonneg _)]; exact phiB_le_one _
  · rw [abs_le]; constructor <;> linarith [phiB_nonneg ((1/4) * (t / scl j)),
      phiB_le_one ((1/4) * (t / scl j)), phiB_nonneg (2 * (t / scl j)),
      phiB_le_one (2 * (t / scl j))]

/-- on the support of the fattened symbol, `1 + t² ≥ 4^j / 16`. -/
theorem one_add_sq_ge_of_symF {j : ℕ} {t : ℝ} (h : symF j t ≠ 0) :
    (4 : ℝ) ^ j / 16 ≤ 1 + t ^ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num; nlinarith [sq_nonneg t]
  · have hs : 1 / 2 < |t / scl j| := by
      by_contra h4; push Not at h4; apply h
      unfold symF baseF; rw [ite_eq_right_iff.2 (fun h => absurd h hj.ne')]
      change phiB (1 / 4 * (t / scl j)) - phiB (2 * (t / scl j)) = 0
      rw [phiB_eq_one (by rw [abs_mul]; norm_num; linarith),
        phiB_eq_one (by rw [abs_mul]; norm_num; linarith)]; ring
    have hsc : scl j = 2 ^ (j - 1) := by
      unfold scl; rw [ite_eq_right_iff.2 (fun h => absurd h hj.ne')]
    rw [abs_div, abs_of_pos (scl_pos j), lt_div_iff₀ (scl_pos j), hsc] at hs
    have h4 : (4 : ℝ) ^ j = (2 ^ (j - 1)) ^ 2 * 4 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
      simp only [zero_add, Nat.add_sub_cancel]; rw [pow_succ]; ring_nf
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    have : (2 : ℝ) ^ (j - 1) / 2 ≤ |t| := by linarith
    have h0 : 0 ≤ (2 : ℝ) ^ (j - 1) / 2 := by positivity
    have := mul_le_mul this this h0 (abs_nonneg t)
    rw [← sq, ← sq, sq_abs] at this
    rw [h4]; nlinarith


/-! ### Pieces -/

theorem norm_planeConv_le {K : ℝ × ℝ → ℂ} (hK : Integrable K) {f : R3 → ℂ} {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (x : R3) : ‖planeConv K f x‖ ≤ (∫ y, ‖K y‖) * M := by
  unfold planeConv
  calc ‖∫ y, K y * f (x - pl y)‖ ≤ ∫ y, ‖K y * f (x - pl y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖K y‖ * M := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
          (hK.norm.mul_const M) (Filter.Eventually.of_forall fun y => ?_)
        simp only [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    _ = (∫ y, ‖K y‖) * M := integral_mul_const _ _

theorem continuous_planeConv {K : ℝ × ℝ → ℂ} (hK : Integrable K) {f : R3 → ℂ}
    (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) : Continuous (planeConv K f) := by
  unfold planeConv
  refine continuous_of_dominated (bound := fun y => ‖K y‖ * M) (fun x => ?_)
    (fun x => Filter.Eventually.of_forall fun y => ?_) (hK.norm.mul_const M)
    (Filter.Eventually.of_forall fun y => ?_)
  · exact hK.aestronglyMeasurable.mul
      (hf.comp (continuous_const.sub (by unfold pl; fun_prop))).aestronglyMeasurable
  · simp only [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · exact continuous_const.mul (hf.comp (continuous_id.sub continuous_const))


/-- the level-`(j,k)` box kernels: `𝓕 KK = sym j (ξ₁) sym k (ξ₂)`, and their fattenings. -/
def KK (j k : ℕ) : ℝ × ℝ → ℂ := scaleK (scl j) (scl k) (kerOf (base j)) (kerOf (base k))
def KKF (j k : ℕ) : ℝ × ℝ → ℂ := scaleK (scl j) (scl k) (kerOf (baseF j)) (kerOf (baseF k))

/-- the `(j,k)` Littlewood–Paley piece of `g` in the `e₁₂` plane, with the fattening built in. -/
def piece (g : R3 → ℂ) (j k : ℕ) : R3 → ℂ := planeConv (KK j k) (planeConv (KKF j k) g)

theorem integrable_scaleK {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {k1 k2 : ℝ → ℂ}
    (hk1 : Integrable k1) (hk2 : Integrable k2) : Integrable (scaleK μ l k1 k2) := by
  unfold scaleK
  exact ((hk1.comp_mul_left' hμ.ne').const_mul _).mul_prod ((hk2.comp_mul_left' hl.ne').const_mul _)

theorem integrable_KK (j k : ℕ) : Integrable (KK j k) :=
  integrable_scaleK (scl_pos j) (scl_pos k) (isBumpProfile_base j).integrable_kerOf
    (isBumpProfile_base k).integrable_kerOf
theorem integrable_KKF (j k : ℕ) : Integrable (KKF j k) :=
  integrable_scaleK (scl_pos j) (scl_pos k) (isBumpProfile_baseF j).integrable_kerOf
    (isBumpProfile_baseF k).integrable_kerOf
theorem measurable_KK (j k : ℕ) : Measurable (KK j k) :=
  measurable_scaleK (isBumpProfile_base j).continuous_kerOf.measurable
    (isBumpProfile_base k).continuous_kerOf.measurable
theorem measurable_KKF (j k : ℕ) : Measurable (KKF j k) :=
  measurable_scaleK (isBumpProfile_baseF j).continuous_kerOf.measurable
    (isBumpProfile_baseF k).continuous_kerOf.measurable

theorem fourier_KK_conv {j k : ℕ} {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (ξ : R3) :
    𝓕 (planeConv (KK j k) f) ξ =
      (sym j (inner ℝ (ev 0) ξ) * sym k (inner ℝ (ev 1) ξ) : ℝ) * 𝓕 f ξ := by
  unfold KK
  rw [fourier_planeConv_scaleK (scl_pos j) (scl_pos k) (isBumpProfile_base j).integrable_kerOf
    (isBumpProfile_base k).integrable_kerOf (isBumpProfile_base j).continuous_kerOf.measurable
    (isBumpProfile_base k).continuous_kerOf.measurable hf hfm,
    (isBumpProfile_base j).fourier_kerOf, (isBumpProfile_base k).fourier_kerOf]
  simp [sym]

theorem fourier_KKF_conv {j k : ℕ} {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f)
    (ξ : R3) : 𝓕 (planeConv (KKF j k) f) ξ =
      (symF j (inner ℝ (ev 0) ξ) * symF k (inner ℝ (ev 1) ξ) : ℝ) * 𝓕 f ξ := by
  unfold KKF
  rw [fourier_planeConv_scaleK (scl_pos j) (scl_pos k) (isBumpProfile_baseF j).integrable_kerOf
    (isBumpProfile_baseF k).integrable_kerOf (isBumpProfile_baseF j).continuous_kerOf.measurable
    (isBumpProfile_baseF k).continuous_kerOf.measurable hf hfm,
    (isBumpProfile_baseF j).fourier_kerOf, (isBumpProfile_baseF k).fourier_kerOf]
  simp [symF]

theorem fourier_piece {g : R3 → ℂ} (hg : Integrable g) (hgm : Measurable g) (j k : ℕ) (ξ : R3) :
    𝓕 (piece g j k) ξ =
      (sym j (inner ℝ (ev 0) ξ) * sym k (inner ℝ (ev 1) ξ) : ℝ) * 𝓕 g ξ := by
  unfold piece
  rw [fourier_KK_conv (integrable_planeConv (integrable_KKF j k) (measurable_KKF j k) hg hgm)
    (measurable_planeConv (measurable_KKF j k) hgm), fourier_KKF_conv hg hgm]
  by_cases h1 : sym j (inner ℝ (ev 0) ξ) = 0
  · simp [h1]
  by_cases h2 : sym k (inner ℝ (ev 1) ξ) = 0
  · simp [h2]
  rw [symF_eq_one h1, symF_eq_one h2]; simp


theorem abs_sym_le_one (j : ℕ) (t : ℝ) : |sym j t| ≤ 1 := by
  unfold sym base; split_ifs
  · rw [abs_of_nonneg (phiB_nonneg _)]; exact phiB_le_one _
  · change |phiB (1 / 2 * (t / scl j)) - phiB (t / scl j)| ≤ 1
    rw [abs_le]; constructor <;> linarith [phiB_nonneg ((1/2) * (t / scl j)),
      phiB_le_one ((1/2) * (t / scl j)), phiB_nonneg (t / scl j), phiB_le_one (t / scl j)]

theorem continuous_sym (j : ℕ) : Continuous (sym j) := by
  unfold sym
  exact (isBumpProfile_base j).1.continuous.comp (continuous_id.div_const _)

theorem continuous_symF (j : ℕ) : Continuous (symF j) := by
  unfold symF
  exact (isBumpProfile_baseF j).1.continuous.comp (continuous_id.div_const _)

theorem continuous_inner_ev (i : Fin 3) : Continuous fun ξ : R3 => inner ℝ (ev i) ξ :=
  continuous_const.inner continuous_id

/-- the frequency multiplier of the `(j,k)` piece. -/
def mult (j k : ℕ) (ξ : R3) : ℝ := sym j (inner ℝ (ev 0) ξ) * sym k (inner ℝ (ev 1) ξ)

theorem continuous_mult (j k : ℕ) : Continuous (mult j k) :=
  ((continuous_sym j).comp (continuous_inner_ev 0)).mul
    ((continuous_sym k).comp (continuous_inner_ev 1))

theorem abs_mult_le_one (j k : ℕ) (ξ : R3) : |mult j k ξ| ≤ 1 := by
  unfold mult; rw [abs_mul]
  have := mul_le_mul (abs_sym_le_one j (inner ℝ (ev 0) ξ)) (abs_sym_le_one k (inner ℝ (ev 1) ξ))
    (abs_nonneg _) zero_le_one
  linarith

theorem norm_le_integral_fourier {g : R3 → ℂ} (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 g)) (x : R3) : ‖g x‖ ≤ ∫ ξ, ‖𝓕 g ξ‖ := by
  rw [← hg.fourierInv_fourier_eq hFg hgc.continuousAt, fourierInv_eq_fourier_neg]
  exact norm_fourier_le_integral_norm _ _

/-- the pieces of a nice `g` are nice. -/
theorem piece_nice {g : R3 → ℂ} (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 g)) (j k : ℕ) :
    Integrable (piece g j k) ∧ Continuous (piece g j k) ∧ Integrable (𝓕 (piece g j k)) := by
  have hgm := hgc.measurable
  have hb := norm_le_integral_fourier hg hgc hFg
  have hi1 := integrable_planeConv (integrable_KKF j k) (measurable_KKF j k) hg hgm
  have hc1 := continuous_planeConv (integrable_KKF j k) hgc hb
  refine ⟨integrable_planeConv (integrable_KK j k) (measurable_KK j k) hi1 hc1.measurable,
    continuous_planeConv (integrable_KK j k) hc1 (norm_planeConv_le (integrable_KKF j k) hb), ?_⟩
  have he : 𝓕 (piece g j k) = fun ξ => (mult j k ξ : ℂ) * 𝓕 g ξ := by
    funext ξ; rw [fourier_piece hg hgm]; rfl
  rw [he]
  refine hFg.norm.mono'
    ((Complex.continuous_ofReal.comp (continuous_mult j k)).aestronglyMeasurable.mul
      hFg.aestronglyMeasurable) (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_mult_le_one j k ξ)


theorem integrable_char_smul {F : R3 → ℂ} (hF : Integrable F) {c : R3 → ℂ} (hc : Continuous c)
    (hc1 : ∀ ξ, ‖c ξ‖ ≤ 1) (x : R3) :
    Integrable fun ξ => 𝐞 (inner ℝ ξ x) • (c ξ * F ξ) := by
  refine hF.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · have h1 : Continuous fun ξ : R3 => ((𝐞 (inner ℝ ξ x) : Circle) : ℂ) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner (continuous_const : Continuous fun _ : R3 => x)))
    refine (h1.aestronglyMeasurable.mul (hc.aestronglyMeasurable.mul
      hF.aestronglyMeasurable)).congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Circle.smul_def]; rfl
  · rw [Circle.norm_smul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc1 ξ)

/-- **Littlewood–Paley decomposition** in the `e₁₂` plane: `|g| ≤ Σ |pieces|` pointwise. -/
theorem enorm_le_tsum_piece {g : R3 → ℂ} (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 g)) (x : R3) :
    ‖g x‖ₑ ≤ ∑' p : ℕ × ℕ, ‖piece g p.1 p.2 x‖ₑ := by
  have hgm := hgc.measurable
  have hmc : ∀ j k, Continuous fun ξ => (mult j k ξ : ℂ) := fun j k =>
    Complex.continuous_ofReal.comp (continuous_mult j k)
  have hm1 : ∀ j k ξ, ‖(mult j k ξ : ℂ)‖ ≤ 1 := fun j k ξ => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_mult_le_one j k ξ
  have hpx : ∀ j k, piece g j k x = ∫ ξ, 𝐞 (inner ℝ ξ x) • ((mult j k ξ : ℂ) * 𝓕 g ξ) := by
    intro j k
    obtain ⟨h1, h2, h3⟩ := piece_nice hg hgc hFg j k
    rw [← h1.fourierInv_fourier_eq h3 h2.continuousAt, fourierInv_eq]
    congr 1; funext ξ; rw [fourier_piece hg hgm]; rfl
  set Φ : ℕ → R3 → ℂ := fun N ξ =>
    ((phiB (inner ℝ (ev 0) ξ / 2 ^ N) * phiB (inner ℝ (ev 1) ξ / 2 ^ N) : ℝ) : ℂ)
  have hpt : ∀ N ξ, ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      𝐞 (inner ℝ ξ x) • ((mult j k ξ : ℂ) * 𝓕 g ξ) = 𝐞 (inner ℝ ξ x) • (Φ N ξ * 𝓕 g ξ) := by
    intro N ξ
    simp_rw [← Finset.smul_sum, ← Finset.sum_mul]
    congr 2
    simp only [Φ, mult, Complex.ofReal_mul, ← Finset.sum_mul_sum]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, sum_sym, sum_sym]
  have hS : ∀ N, ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), piece g j k x =
      ∫ ξ, 𝐞 (inner ℝ ξ x) • (Φ N ξ * 𝓕 g ξ) := by
    intro N
    have hI := fun j k => integrable_char_smul hFg (hmc j k) (hm1 j k) x
    calc ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), piece g j k x
        = ∑ j ∈ Finset.range (N + 1), ∫ ξ, ∑ k ∈ Finset.range (N + 1),
            𝐞 (inner ℝ ξ x) • ((mult j k ξ : ℂ) * 𝓕 g ξ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [hpx]; rw [integral_finsetSum _ fun k _ => hI j k]
      _ = ∫ ξ, ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            𝐞 (inner ℝ ξ x) • ((mult j k ξ : ℂ) * 𝓕 g ξ) :=
          (integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hI j k).symm
      _ = _ := by simp_rw [hpt]
  have hlim : Filter.Tendsto (fun N => ∫ ξ, 𝐞 (inner ℝ ξ x) • (Φ N ξ * 𝓕 g ξ))
      Filter.atTop (nhds (g x)) := by
    rw [← hg.fourierInv_fourier_eq hFg hgc.continuousAt, fourierInv_eq]
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖𝓕 g ξ‖) (fun N => ?_) hFg.norm
      (fun N => Filter.Eventually.of_forall fun ξ => ?_) (Filter.Eventually.of_forall fun ξ => ?_)
    · have hΦc : Continuous (Φ N) := Complex.continuous_ofReal.comp
        ((contDiff_phiB.continuous.comp ((continuous_inner_ev 0).div_const _)).mul
          (contDiff_phiB.continuous.comp ((continuous_inner_ev 1).div_const _)))
      have hΦ1 : ∀ ξ, ‖Φ N ξ‖ ≤ 1 := fun ξ => by
        simp only [Φ, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (phiB_nonneg _)]
        exact mul_le_one' (phiB_le_one _) (phiB_nonneg _) (phiB_le_one _)
      exact (integrable_char_smul hFg hΦc hΦ1 x).aestronglyMeasurable
    · rw [Circle.norm_smul, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      simp only [Φ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (phiB_nonneg _)]
      exact mul_le_one' (phiB_le_one _) (phiB_nonneg _) (phiB_le_one _)
    · have hev : ∀ t : ℝ, ∀ᶠ N : ℕ in Filter.atTop, phiB (t / 2 ^ N) = 1 := fun t => by
        filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
          (one_lt_two (α := ℝ))).eventually_ge_atTop |t|] with N hN
        apply phiB_eq_one
        rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ N), div_le_one (by positivity)]
        exact hN
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev (inner ℝ (ev 0) ξ), hev (inner ℝ (ev 1) ξ)] with N h0 h1
      simp [Φ, h0, h1]
  have hle : ∀ N, ‖∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), piece g j k x‖ₑ ≤
      ∑' p : ℕ × ℕ, ‖piece g p.1 p.2 x‖ₑ := by
    intro N
    calc _ ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), ‖piece g j k x‖ₑ :=
          (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => eNorm_sum_le _ _)
      _ = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ‖piece g p.1 p.2 x‖ₑ :=
          (Finset.sum_product (f := fun p : ℕ × ℕ => ‖piece g p.1 p.2 x‖ₑ) _ _).symm
      _ ≤ _ := sum_le_tsum _
  have hlim' := (continuous_eNorm.tendsto (g x)).comp (hlim.congr fun N => (hS N).symm)
  exact le_of_tendsto' hlim' hle


/-! ### Per-piece bound -/

theorem memLp_two_of_bound {f : R3 → ℂ} (hf : Integrable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  refine (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.norm.pow 2)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

theorem eLpNorm_two_eq_lintegral {f : R3 → ℂ} (hf : Measurable f) :
    eLpNorm f 2 volume = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  norm_num

/-- `L¹` and `L²` masses of a profile's kernel. -/
def kA (q : ℝ) (b : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ s, ‖kerOf b s‖ₑ ^ q

/-- the kernel constant of the `(j,k)` box for the exponent `r`. -/
def boxC (r : ℝ) (j k : ℕ) : ℝ≥0∞ :=
  (((kA 2 (base j) * kA 2 (base k)) ^ (1 / 2 : ℝ)) ^ (r - 2) *
    (kA 1 (base j) * kA 1 (base k)) ^ (2 : ℝ)) ^ (1 / r)

theorem boxC_alg (X P Q : ℝ≥0∞) {r : ℝ} (hr : 2 ≤ r) :
    (((X ^ (2 - 1 : ℝ) * P) ^ (1 / 2 : ℝ)) ^ (r - 2) * Q ^ (2 : ℝ)) ^ (1 / r) =
      X ^ ((r - 2) / (2 * r)) * ((P ^ (1 / 2 : ℝ)) ^ (r - 2) * Q ^ (2 : ℝ)) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  norm_num
  rw [ENNReal.mul_rpow_of_nonneg X P (by norm_num : (0:ℝ) ≤ 1 / 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0:ℝ) ≤ r - 2), mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ r⁻¹), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  congr 2
  field_simp

theorem mixLpq_piece_le {r : ℝ} (hr : 2 ≤ r) {g : R3 → ℂ} (hgm : Measurable g)
    (j k : ℕ) :
    mixLpq 2 r (piece g j k) ≤ ENNReal.ofReal (scl j * scl k) ^ ((r - 2) / (2 * r)) *
      boxC r j k * eLpNorm (planeConv (KKF j k) g) 2 volume := by
  have hr0 : 0 < r := by linarith
  have hfm := measurable_planeConv (measurable_KKF j k) hgm
  have h := mixLpq_planeConv_le hr (measurable_KK j k) hfm
  rw [← eLpNorm_two_eq_lintegral hfm] at h
  refine h.trans (le_of_eq ?_)
  have hb1 := (isBumpProfile_base j).continuous_kerOf.measurable
  have hb2 := (isBumpProfile_base k).continuous_kerOf.measurable
  have h2 := lintegral_scaleK_rpow (scl_pos j) (scl_pos k) (q := 2) (by norm_num) hb1 hb2
  have h1 := lintegral_scaleK_rpow (scl_pos j) (scl_pos k) (q := 1) (by norm_num) hb1 hb2
  simp only [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, one_mul] at h1
  unfold boxC kA
  rw [show (∫⁻ y, ‖KK j k y‖ₑ) = ∫⁻ y, ‖scaleK (scl j) (scl k) (kerOf (base j))
      (kerOf (base k)) y‖ₑ from rfl, h1,
    show (∫⁻ y, ‖KK j k y‖ₑ ^ (2 : ℝ)) = ∫⁻ y, ‖scaleK (scl j) (scl k) (kerOf (base j))
      (kerOf (base k)) y‖ₑ ^ (2 : ℝ) from rfl, h2]
  simp only [ENNReal.rpow_one]
  rw [boxC_alg _ _ _ hr]


/-- the frequency weight `⟨ξ₁₂⟩^{2σ'}`. -/
def wt (σ' : ℝ) (ξ : R3) : ℝ := (1 + inner ℝ (ev 0) ξ ^ 2 + inner ℝ (ev 1) ξ ^ 2) ^ σ'

theorem box_low_freq {j k : ℕ} {a b : ℝ} (ha : symF j a ≠ 0) (hb : symF k b ≠ 0) :
    (2 : ℝ) ^ (j + k) / 16 ≤ 1 + a ^ 2 + b ^ 2 := by
  have h1 := one_add_sq_ge_of_symF ha
  have h2 := one_add_sq_ge_of_symF hb
  have e1 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
    rw [← pow_mul, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have e2 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  rw [pow_add]; rw [e1] at h1; rw [e2] at h2
  nlinarith [sq_nonneg ((2:ℝ) ^ j - 2 ^ k)]

theorem sq_symF_le_wt {σ' : ℝ} (hσ' : 0 ≤ σ') (j k : ℕ) (ξ : R3) :
    (symF j (inner ℝ (ev 0) ξ) * symF k (inner ℝ (ev 1) ξ)) ^ 2 ≤
      ((2 : ℝ) ^ (j + k) / 16) ^ (-σ') * wt σ' ξ := by
  set a := inner ℝ (ev 0) ξ; set b := inner ℝ (ev 1) ξ
  by_cases hab : symF j a * symF k b = 0
  · rw [hab]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; unfold wt
    positivity
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 hab
  have hl := box_low_freq ha hb
  have hpos : (0 : ℝ) < 2 ^ (j + k) / 16 := by positivity
  have h1 : (symF j a * symF k b) ^ 2 ≤ 1 := by
    rw [mul_pow]
    have := abs_symF_le_one j a; have := abs_symF_le_one k b
    exact mul_le_one' ((sq_le_one_iff_abs_le_one _).2 ‹_›) (sq_nonneg _)
      ((sq_le_one_iff_abs_le_one _).2 this)
  refine h1.trans ?_
  unfold wt
  rw [Real.rpow_neg hpos.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
  exact Real.rpow_le_rpow hpos.le hl hσ'

/-- the weighted Fourier mass of `g`. -/
def wMass (σ' : ℝ) (g : R3 → ℂ) : ℝ≥0∞ :=
  (∫⁻ ξ, ENNReal.ofReal (wt σ' ξ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem eLpNorm_KKF_le {σ' : ℝ} (hσ' : 0 ≤ σ') {g : R3 → ℂ} (hg : Integrable g)
    (hgc : Continuous g) (hFg : Integrable (𝓕 g)) (j k : ℕ) :
    eLpNorm (planeConv (KKF j k) g) 2 volume ≤
      ENNReal.ofReal (((2 : ℝ) ^ (j + k) / 16) ^ (-σ')) ^ (1 / 2 : ℝ) * wMass σ' g := by
  have hgm := hgc.measurable
  have hi := integrable_planeConv (integrable_KKF j k) (measurable_KKF j k) hg hgm
  have hm2 := memLp_two_of_bound hi (norm_planeConv_le (integrable_KKF j k)
    (norm_le_integral_fourier hg hgc hFg))
  rw [← eLpNorm_two_fourier hi hm2]
  have he : 𝓕 (planeConv (KKF j k) g) = fun ξ =>
      ((symF j (inner ℝ (ev 0) ξ) * symF k (inner ℝ (ev 1) ξ) : ℝ) : ℂ) * 𝓕 g ξ := by
    funext ξ; exact fourier_KKF_conv hg hgm ξ
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (memLp_two_fourier hi hm2).aestronglyMeasurable, he]
  norm_num
  set c := ((2 : ℝ) ^ (j + k) / 16) ^ (-σ')
  unfold wMass
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  norm_num
  gcongr with ξ
  have key := sq_symF_le_wt hσ' j k ξ
  have hA : ∀ x : ℝ, ‖(x : ℂ)‖ₑ = ENNReal.ofReal |x| := fun x => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  rw [hA, hA, ← ENNReal.ofReal_mul (abs_nonneg _), mul_pow, ← ENNReal.ofReal_pow (by positivity),
    ← abs_mul, sq_abs, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr


/-! ### Summation -/

theorem base_min (j : ℕ) : base j = base (min j 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · rw [Nat.min_eq_right hj]; unfold base; simp [hj.ne']

theorem boxC_le_sum (r : ℝ) (j k : ℕ) :
    boxC r j k ≤ ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, boxC r a b := by
  have : boxC r j k = boxC r (min j 1) (min k 1) := by unfold boxC; rw [← base_min, ← base_min]
  rw [this]
  calc boxC r (min j 1) (min k 1) ≤ ∑ b ∈ Finset.range 2, boxC r (min j 1) b :=
        Finset.single_le_sum (f := fun b => boxC r (min j 1) b) (fun _ _ => zero_le)
          (Finset.mem_range.2 (by omega))
    _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range 2, boxC r a b)
          (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))

theorem kA_ne_top {q : ℝ} (hq : 1 ≤ q) (j : ℕ) : kA q (base j) ≠ ⊤ :=
  (isBumpProfile_base j).lintegral_kerOf_ne_top hq

theorem boxC_ne_top {r : ℝ} (hr : 2 ≤ r) (j k : ℕ) : boxC r j k ≠ ⊤ := by
  have hr0 : 0 < r := by linarith
  unfold boxC
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ?_ ?_)
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) (ENNReal.mul_ne_top (kA_ne_top (by norm_num) j) (kA_ne_top (by norm_num) k)))
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (kA_ne_top le_rfl j) (kA_ne_top le_rfl k))

theorem scl_mul_le (j k : ℕ) : scl j * scl k ≤ 2 ^ (j + k) := by
  have h : ∀ j : ℕ, scl j ≤ 2 ^ j := fun j => by
    unfold scl; split_ifs with hj
    · exact one_le_pow₀ (by norm_num)
    · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  rw [pow_add]
  exact mul_le_mul (h j) (h k) (scl_pos k).le (by positivity)

theorem scalar_le {σ σ' : ℝ} (hσ : 0 ≤ σ) (j k : ℕ) :
    (scl j * scl k) ^ (σ / 2) * (((2 : ℝ) ^ (j + k) / 16) ^ (-σ')) ^ (1 / 2 : ℝ) ≤
      4 ^ σ' * (2 ^ ((σ - σ') / 2)) ^ (j + k) := by
  set n := j + k
  have h1 : (scl j * scl k) ^ (σ / 2) ≤ ((2 : ℝ) ^ n) ^ (σ / 2) :=
    Real.rpow_le_rpow (mul_pos (scl_pos j) (scl_pos k)).le (scl_mul_le j k) (by positivity)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  have e1 : ((2 : ℝ) ^ n) ^ (σ / 2) = 2 ^ ((n : ℝ) * (σ / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have e2 : (((2 : ℝ) ^ n / 16) ^ (-σ')) ^ (1 / 2 : ℝ) = 2 ^ (((n : ℝ) - 4) * (-σ' / 2)) := by
    rw [← Real.rpow_mul (by positivity), show (2 : ℝ) ^ n / 16 = 2 ^ ((n : ℝ) - 4) by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]; norm_num, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have e3 : (4 : ℝ) ^ σ' = 2 ^ (2 * σ') := by
    rw [Real.rpow_mul (by norm_num)]; norm_num
  have e4 : ((2 : ℝ) ^ ((σ - σ') / 2)) ^ n = 2 ^ ((σ - σ') / 2 * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [e1, e2, e3, e4, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  ring_nf


theorem two_le_r {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) : 2 ≤ 2 / (1 - σ) := by
  rw [le_div_iff₀ (by linarith)]; nlinarith

theorem mixLpq_piece_le_geom {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1)
    {g : R3 → ℂ} (hg : Integrable g) (hgc : Continuous g) (hFg : Integrable (𝓕 g)) (j k : ℕ) :
    mixLpq 2 (2 / (1 - σ)) (piece g j k) ≤
      (∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, boxC (2 / (1 - σ)) a b) *
        ENNReal.ofReal (4 ^ σ') * ENNReal.ofReal (2 ^ ((σ - σ') / 2)) ^ (j + k) *
          wMass σ' g := by
  set r := 2 / (1 - σ)
  have hr := two_le_r hσ0.le hσ1
  have hσ' : 0 ≤ σ' := by linarith
  have hexp : (r - 2) / (2 * r) = σ / 2 := by
    simp only [r]; field_simp; ring
  have h := (mixLpq_piece_le hr hgc.measurable j k).trans
    (mul_le_mul_right (eLpNorm_KKF_le hσ' hg hgc hFg j k) _)
  rw [hexp] at h
  refine h.trans ?_
  set M := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, boxC r a b
  have hs := scalar_le (σ' := σ') hσ0.le j k
  have hX : ENNReal.ofReal (scl j * scl k) ^ (σ / 2) *
      ENNReal.ofReal (((2 : ℝ) ^ (j + k) / 16) ^ (-σ')) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (4 ^ σ') * ENNReal.ofReal (2 ^ ((σ - σ') / 2)) ^ (j + k) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_pos (scl_pos j) (scl_pos k)).le (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos (scl_pos j) (scl_pos k)).le _),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hs
  calc ENNReal.ofReal (scl j * scl k) ^ (σ / 2) * boxC r j k *
        (ENNReal.ofReal (((2 : ℝ) ^ (j + k) / 16) ^ (-σ')) ^ (1 / 2 : ℝ) * wMass σ' g)
      = boxC r j k * (ENNReal.ofReal (scl j * scl k) ^ (σ / 2) *
        ENNReal.ofReal (((2 : ℝ) ^ (j + k) / 16) ^ (-σ')) ^ (1 / 2 : ℝ)) * wMass σ' g := by ring
    _ ≤ M * (ENNReal.ofReal (4 ^ σ') * ENNReal.ofReal (2 ^ ((σ - σ') / 2)) ^ (j + k)) *
        wMass σ' g := by gcongr; exact boxC_le_sum r j k
    _ = _ := by ring


/-- **T2: slice Sobolev embedding** `H^{σ'}_{e₁₂}L² ⊂ L²_{e₃}L^{2/(1−σ)}_{e₁₂}` for `σ < σ'`. -/
theorem slice_sobolev {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : R3 → ℂ, Integrable g → Continuous g → Integrable (𝓕 g) →
      mixLpq 2 (2 / (1 - σ)) g ≤ C * wMass σ' g := by
  set r := 2 / (1 - σ)
  have hr := two_le_r hσ0.le hσ1
  set M := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, boxC r a b
  set ρ := ENNReal.ofReal (2 ^ ((σ - σ') / 2))
  have hρ : ρ < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨M * ENNReal.ofReal (4 ^ σ') * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹), ?_, ?_⟩
  · have hM : M ≠ ⊤ := ENNReal.sum_ne_top.2 fun a _ => ENNReal.sum_ne_top.2 fun b _ =>
      boxC_ne_top hr a b
    have hi : (1 - ρ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne'
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top hi hi)
  intro g hg hgc hFg
  have hr1 : (1 : ℝ) ≤ r := by linarith
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  have hcont : ∀ j k, Continuous (piece g j k) := fun j k => (piece_nice hg hgc hFg j k).2.1
  have hdec : ∀ x, ‖g x‖ₑ ≤ ∑' n, ‖piece g (e n).1 (e n).2 x‖ₑ := fun x => by
    rw [e.tsum_eq (fun p => ‖piece g p.1 p.2 x‖ₑ)]; exact enorm_le_tsum_piece hg hgc hFg x
  have h1 := mixLpq_le_tsum one_le_two hr1
    (fun n => (hcont (e n).1 (e n).2).measurable.eNorm) hdec
  rw [e.tsum_eq (fun p => mixLpq 2 r (piece g p.1 p.2))] at h1
  refine h1.trans ?_
  calc ∑' p : ℕ × ℕ, mixLpq 2 r (piece g p.1 p.2)
      ≤ ∑' p : ℕ × ℕ, M * ENNReal.ofReal (4 ^ σ') * wMass σ' g * (ρ ^ p.1 * ρ ^ p.2) := by
        refine tsum_le_tsum fun p => ?_
        refine (mixLpq_piece_le_geom hσ0 hσσ' hσ1 hg hgc hFg p.1 p.2).trans (le_of_eq ?_)
        rw [pow_add]; ring
    _ = M * ENNReal.ofReal (4 ^ σ') * wMass σ' g * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) := by
        rw [ENNReal.tsum_mul_left, tsum_prod' (f := fun p : ℕ × ℕ => ρ ^ p.1 * ρ ^ p.2)]
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    _ = _ := by ring


/-- the frequency weight in the frame `V`. -/
def wtF (V : R3 ≃ₗᵢ[ℝ] R3) (σ' : ℝ) (ξ : R3) : ℝ :=
  (1 + inner ℝ (V (ev 0)) ξ ^ 2 + inner ℝ (V (ev 1)) ξ ^ 2) ^ σ'

/-- the weighted Fourier mass in the frame `V`. -/
def wMassF (V : R3 ≃ₗᵢ[ℝ] R3) (σ' : ℝ) (g : R3 → ℂ) : ℝ≥0∞ :=
  (∫⁻ ξ, ENNReal.ofReal (wtF V σ' ξ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem wMass_comp (V : R3 ≃ₗᵢ[ℝ] R3) (σ' : ℝ) (g : R3 → ℂ) :
    wMass σ' (g ∘ V) = wMassF V σ' g := by
  unfold wMass wMassF
  congr 1
  have hF : 𝓕 (g ∘ V) = (𝓕 g) ∘ V := by funext ξ; exact fourier_comp_linearIsometry V g ξ
  rw [hF]
  have hw : ∀ ξ, wt σ' ξ = wtF V σ' (V ξ) := fun ξ => by
    unfold wt wtF; rw [V.inner_map_map, V.inner_map_map]
  simp_rw [hw]
  exact V.measurePreserving.lintegral_comp_emb V.toHomeomorph.measurableEmbedding
    (fun η => ENNReal.ofReal (wtF V σ' η) * ‖𝓕 g η‖ₑ ^ (2 : ℝ))

/-- **T2, frame form**: for every frame `V`,
`‖g ∘ V‖_{L²_{e₃}L^{2/(1−σ)}_{e₁₂}} ≤ C ‖⟨ξ_{V e₁₂}⟩^{σ'} 𝓕 g‖₂`. -/
theorem slice_sobolev_frame {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℂ), Integrable g → Continuous g →
      Integrable (𝓕 g) → mixLpq 2 (2 / (1 - σ)) (g ∘ V) ≤ C * wMassF V σ' g := by
  obtain ⟨C, hC, h⟩ := slice_sobolev hσ0 hσσ' hσ1
  refine ⟨C, hC, fun V g hg hgc hFg => ?_⟩
  have hgV : Integrable (g ∘ V) :=
    (V.measurePreserving.integrable_comp_emb V.toHomeomorph.measurableEmbedding).2 hg
  have hF : 𝓕 (g ∘ V) = (𝓕 g) ∘ V := by funext ξ; exact fourier_comp_linearIsometry V g ξ
  have hFV : Integrable (𝓕 (g ∘ V)) := by
    rw [hF]
    exact (V.measurePreserving.integrable_comp_emb V.toHomeomorph.measurableEmbedding).2 hFg
  rw [← wMass_comp]
  exact h (g ∘ V) hgV (hgc.comp V.continuous) hFV

end MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
