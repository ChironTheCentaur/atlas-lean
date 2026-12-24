/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularModes
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrorsSmooth
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSRotation

/-!
# The Angular Induction (Qiu, `sec:ang`)

The strong induction on the order `k` that proves Qiu's Theorem `thm:sep` (rotation invariance of
the separated limit moments) for one chart rotation `C : ChartRot ρ`, following Z. Qiu,
*Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section "The angular induction".

## Contour form of the angular-mode lemmas

The Lean outputs of eq.(one) (`TruncatedCharts.eq_one_of_truncations`, #1195) and eq.(two)
(`TruncatedEvenLawReal.eq_two_of_lawPolar_sepTwo`, #1192) bound the entire extension `F` of `Q`
only on the contours `|Im θ| = Y k - 2` of a height sequence `Y k → ∞`, with exponent
`(a + ε k)(Y k - 2)`, `ε k → 0` (`ContourGrowth`). `AngularModes` (#999) needs a bound
`C exp (a |Im z|)` on all of `ℂ`, which eq.(one)/(two) do not give. The contour versions below
need only the sequence of contours:

* `lineCoeff_eq_zero_of_contour`: the `n`-th Fourier coefficient vanishes if `a < 2π|n|/T`;
* `eq_const_of_contour` (`a < 4`, odd orders, `a = 2μ = 12/5`) and `eq_band_of_contour`
  (`a < 8`, even orders, `a = 4μ = 24/5`), with period `π/2` obtained from the real-axis period
  by `periodic_of_real`.

## The induction

`rotInvariantSep_all`: for every order `k`, `RotInvariantSep M C.rot k` (#1176), from the named
inputs in `AngularInputs M C ιo ιe Qo Qe`. The configuration families `ιo`, `ιe` and their
angular functions `Qo`, `Qe` are parameters, not fields, and `μ = 6/5` is fixed (`qiuμ`); the
headline `AngularPinned.thm_sep_pinned` fixes the families to Qiu's line configurations with
`lineQ` and `Q_g`, so no input can be chosen to carry the theorem.

* `eqOne m`: eq.(one) at order `2m+1`, assuming `RotInvariantSep` at order `m + m` only
  (balanced outer groups, #1176), in exactly the output shape of `eq_one_of_truncations`;
* `eqTwo m`: eq.(two) at order `2m+2`, same rule, output shape of `eq_two_of_lawPolar_sepTwo`;
* `extConst`, `extBand`: Qiu's passage from the smeared line functions to all separated
  configurations ("concentrate the log Gaussian ... shrink the tests to points ... real
  analytic on `C_k` ... connectedness"). No Lean file states this yet;
* `mirror`: the Gram realization data of Qiu's `lem:two-mirrors` for every band-form tuple; the
  lemma itself is `TwoMirrors.two_mirror_of_smooth` (#1002), applied here.

Order `0` is proved outright. Odd `k = 2m+1` uses `eqOne m` and `eq_const_of_contour`; even
`k = 2m+2` uses `eqTwo m`, `eq_band_of_contour` and `two_mirror_of_smooth`. The induction
hypothesis is used only at order `m + m < k`, so there is no circularity.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open Complex Filter Topology Set
open scoped Real ContDiff
open StatMech.Ising.Scaling.AngularModes

/-! ## Contour versions of the angular-mode lemmas -/

/-- **The output shape of eq.(one) and eq.(two)**: on the contours `|Im θ| = Y k - 2` the
function is bounded by `exp ((a + ε k)(Y k - 2))`, eventually in `k`, with `ε k → 0`. -/
def ContourGrowth (F : ℂ → ℂ) (a : ℝ) (Y : ℕ → ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y k - 2 →
    ‖F θ‖ ≤ Real.exp ((a + ε k) * (Y k - 2))

/-- A line coefficient is bounded by the sup of `Q` on its line. -/
lemma norm_lineCoeff_le_of_line {Q : ℂ → ℂ} {T B : ℝ} (hT : 0 < T) (n : ℤ) (Y : ℝ)
    (hb : ∀ x : ℝ, ‖Q (x + Y * I)‖ ≤ B) :
    ‖lineCoeff Q T n Y‖ ≤ B * Real.exp (2 * π * n * Y / T) * T := by
  unfold lineCoeff
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun x : ℝ => Q (x + Y * I) * exp (-(2 * π * I * n * (x + Y * I)) / T))
    (C := B * Real.exp (2 * π * n * Y / T)) fun x _ => by
      rw [norm_mul, norm_exp]
      have hre : (-(2 * π * I * n * ((x : ℂ) + Y * I)) / T).re = 2 * π * n * Y / T := by
        have : -(2 * π * I * n * ((x : ℂ) + Y * I)) / T =
            ((2 * π * n * Y / T : ℝ) : ℂ) + ((-(2 * π * n * x / T) : ℝ) : ℂ) * I := by
          push_cast; ring_nf; rw [I_sq]; ring
        rw [this]; simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hb x) (Real.exp_pos _).le
  rwa [sub_zero, abs_of_pos hT] at h

/-- **High line coefficients vanish under contour growth.** -/
lemma lineCoeff_eq_zero_of_contour {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {T a : ℝ} (hT : 0 < T)
    (hper : ∀ z, Q (z + T) = Q z) {Y : ℕ → ℝ} (hY : Tendsto Y atTop atTop)
    (hg : ContourGrowth Q a Y) {n : ℤ} (hn : a < 2 * π * |(n : ℝ)| / T) :
    lineCoeff Q T n 0 = 0 := by
  obtain ⟨ε, hε, hb⟩ := hg
  set κ : ℝ := 2 * π * |(n : ℝ)| / T - a with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  -- the height on the side where `e^{-2π i n z / T}` decays
  set Yh : ℕ → ℝ := fun k => if 0 ≤ n then -(Y k - 2) else Y k - 2 with hYh
  have habsY : ∀ k, 2 ≤ Y k → |Yh k| = Y k - 2 := fun k hk => by
    simp only [Yh]
    split_ifs
    · rw [abs_neg, abs_of_nonneg (by linarith)]
    · exact abs_of_nonneg (by linarith)
  have hphase : ∀ k, 2 * π * n * Yh k / T = -(2 * π * |(n : ℝ)| / T) * (Y k - 2) := fun k => by
    simp only [Yh]
    split_ifs with h0
    · rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ n)]; ring
    · rw [abs_of_neg (by exact_mod_cast (not_le.mp h0) : (n : ℝ) < 0)]; ring
  have hbound : ∀ᶠ k in atTop, ‖lineCoeff Q T n 0‖ ≤ T * Real.exp ((ε k - κ) * (Y k - 2)) := by
    filter_upwards [hb, hY.eventually_ge_atTop 2] with k hk hk2
    rw [← lineCoeff_eq_zero_height hQ hT hper n (Yh k)]
    refine (norm_lineCoeff_le_of_line hT n (Yh k) (B := Real.exp ((a + ε k) * (Y k - 2)))
      fun x => hk _ (by simpa using habsY k hk2)).trans (le_of_eq ?_)
    rw [hphase, ← Real.exp_add, hκ]
    ring_nf
  have hlim : Tendsto (fun k => T * Real.exp ((ε k - κ) * (Y k - 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ε k - κ) atTop (𝓝 (0 - κ)) := hε.sub tendsto_const_nhds
    have h2 : Tendsto (fun k => Y k - 2) atTop atTop := tendsto_atTop_add_const_right _ (-2) hY
    have h3 := (Tendsto.neg_mul_atTop (by linarith : (0 : ℝ) - κ < 0) h1 h2)
    simpa using (Real.tendsto_exp_atBot.comp h3).const_mul T
  have : ‖lineCoeff Q T n 0‖ ≤ 0 := ge_of_tendsto hlim hbound
  exact norm_le_zero_iff.mp this

/-- **Finite Fourier series from vanishing line coefficients.** An entire `T`-periodic function
whose line coefficients vanish for `|n| > N` is a trigonometric polynomial of degree `≤ N`. (The
proof of `AngularModes.eq_trigPoly_of_periodic_of_growth`, with its growth input replaced by the
vanishing it was used for.) -/
theorem eq_trigPoly_of_lineCoeff {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {T : ℝ} (hT : 0 < T)
    (hper : ∀ z, Q (z + T) = Q z) (N : ℕ)
    (hz : ∀ n : ℤ, (N : ℤ) < |n| → lineCoeff Q T n 0 = 0) :
    ∃ c : ℤ → ℂ, ∀ z, Q z = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * exp (2 * π * I * n * z / T) := by
  have : Fact (0 < T) := ⟨hT⟩
  set q : ℝ → ℂ := fun x => Q x
  have hq0 : q 0 = q (0 + T) := by simp only [q, zero_add]; rw [← hper]; simp
  have hqc : Continuous q := hQ.continuous.comp continuous_ofReal
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIco T 0 q, AddCircle.liftIco_continuous hq0
    hqc.continuousOn⟩
  have hcoef : ∀ n : ℤ, fourierCoeff F n = (1 / T : ℂ) * lineCoeff Q T n 0 := by
    intro n
    change fourierCoeff (AddCircle.liftIco T 0 q) n = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, lineCoeff, ofReal_zero, zero_mul, add_zero, smul_eq_mul]
    rw [Complex.real_smul]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [q, fourier_coe_apply]
    rw [mul_comm]
    congr 2
    push_cast; ring
  set s := Finset.Icc (-(N : ℤ)) N
  have hvan : ∀ n ∉ s, fourierCoeff F n = 0 := by
    intro n hn
    have hz' : (N : ℤ) < |n| := by
      simp only [s, Finset.mem_Icc, not_and_or, not_le] at hn
      rcases hn with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    rw [hcoef, hz n hz', mul_zero]
  have hzero : ∀ n ∉ s, fourierCoeff F n • (fourier n : C(AddCircle T, ℂ)) = 0 := by
    intro n hn
    rw [hvan n hn, zero_smul]
  have hsum : Summable (fourierCoeff F) := summable_of_ne_finset_zero (s := s) hvan
  refine ⟨fourierCoeff F, ?_⟩
  set P : ℂ → ℂ := fun z => ∑ n ∈ s, fourierCoeff F n * exp (2 * π * I * n * z / T)
  have hreal : ∀ x ∈ Ico (0 : ℝ) T, Q x = P x := by
    intro x hx
    have h1 := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle T)
    have h2 : HasSum (fun i => fourierCoeff F i • fourier i (x : AddCircle T))
        (∑ i ∈ s, fourierCoeff F i • fourier i (x : AddCircle T)) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        have := congrArg (fun g : C(AddCircle T, ℂ) => g (x : AddCircle T)) (hzero i hi)
        simpa using this
    have hFx : F (x : AddCircle T) = Q x := by
      change AddCircle.liftIco T 0 q x = _
      rw [AddCircle.liftIco_coe_apply (by simpa using hx)]
    rw [← hFx, h1.unique h2]
    simp only [P, smul_eq_mul, fourier_coe_apply]
  have hP : Differentiable ℂ P := by
    refine Differentiable.fun_sum fun n _ => ?_
    exact (differentiable_const _).mul (((differentiable_id.const_mul _).div_const _).cexp)
  have hfreq : ∃ᶠ z in 𝓝[≠] ((T / 2 : ℝ) : ℂ), Q z = P z := by
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (T / 2 : ℝ), Q (t : ℂ) = P (t : ℂ) := by
      have : Ico (0 : ℝ) T ∈ 𝓝 (T / 2) := Ico_mem_nhds (by linarith) (by linarith)
      exact eventually_nhdsWithin_of_eventually_nhds
        (Filter.mem_of_superset this fun x hx => hreal x hx)
    have hmap : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (T / 2 : ℝ)) (𝓝[≠] ((T / 2 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_ofReal.continuousWithinAt.tendsto)
        (eventually_nhdsWithin_of_forall fun t ht h => ht (ofReal_injective h))
    exact hmap.frequently hev.frequently
  intro z
  exact (analyticOnNhd_univ_iff_differentiable.mpr hQ).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_univ_iff_differentiable.mpr hP) isPreconnected_univ (mem_univ _) hfreq
    (mem_univ z)

/-- **Real period gives complex period.** An entire function with `F (x + T) = F x` on `ℝ` has
period `T` on `ℂ`. -/
theorem periodic_of_real {F : ℂ → ℂ} (hF : Differentiable ℂ F) {T : ℝ}
    (h : ∀ x : ℝ, F (x + T) = F x) : ∀ z, F (z + T) = F z := by
  have hG : Differentiable ℂ fun z => F (z + T) := hF.comp (differentiable_id.add_const _)
  have := TwoMirrors.eqOn_of_eq_on_real isOpen_univ isPreconnected_univ hG.differentiableOn
    hF.differentiableOn (x₀ := 0) (mem_univ _) fun x _ => by
      exact h x
  exact fun z => this (mem_univ z)

/-- **Odd orders, contour form.** An entire function, `π/2`-periodic on `ℝ`, with contour growth
of rate `a < 4` along heights `Y k → ∞`, is constant. -/
theorem eq_const_of_contour {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hper : ∀ x : ℝ, F (x + (π / 2 : ℝ)) = F x) {a : ℝ} {Y : ℕ → ℝ} (hY : Tendsto Y atTop atTop)
    (hg : ContourGrowth F a Y) (ha : a < 4) : ∀ z, F z = F 0 := by
  have hT : (0 : ℝ) < π / 2 := by positivity
  have hper' := periodic_of_real hF hper
  obtain ⟨c, hc⟩ := eq_trigPoly_of_lineCoeff hF hT hper' 0 fun n hn => by
    refine lineCoeff_eq_zero_of_contour hF hT hper' hY hg ?_
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := by have := hn; push_cast at this; linarith
      exact_mod_cast this
    have : 2 * π * |(n : ℝ)| / (π / 2) = 4 * |(n : ℝ)| := by field_simp; ring
    rw [this]; linarith
  intro z
  rw [hc z, hc 0]
  simp

/-- **Even orders, contour form.** An entire function, `π/2`-periodic on `ℝ`, with contour growth
of rate `a < 8`, has only the angular frequencies `0, ±4`. -/
theorem eq_band_of_contour {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hper : ∀ x : ℝ, F (x + (π / 2 : ℝ)) = F x) {a : ℝ} {Y : ℕ → ℝ} (hY : Tendsto Y atTop atTop)
    (hg : ContourGrowth F a Y) (ha : a < 8) :
    ∃ c0 c4 cm4 : ℂ, ∀ z, F z = c0 + c4 * exp (4 * I * z) + cm4 * exp (-4 * I * z) := by
  have hT : (0 : ℝ) < π / 2 := by positivity
  have hper' := periodic_of_real hF hper
  obtain ⟨c, hc⟩ := eq_trigPoly_of_lineCoeff hF hT hper' 1 fun n hn => by
    refine lineCoeff_eq_zero_of_contour hF hT hper' hY hg ?_
    have h1 : (2 : ℝ) ≤ |(n : ℝ)| := by
      have : (2 : ℤ) ≤ |n| := by have := hn; push_cast at this; linarith
      exact_mod_cast this
    have : 2 * π * |(n : ℝ)| / (π / 2) = 4 * |(n : ℝ)| := by field_simp; ring
    rw [this]; linarith
  refine ⟨c 0, c 1, c (-1), fun z => ?_⟩
  rw [hc z]
  have hs : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e1 : 2 * π * I * ((1 : ℤ) : ℂ) * z / ((π / 2 : ℝ) : ℂ) = 4 * I * z := by
    push_cast; field_simp; ring
  have e2 : 2 * π * I * ((-1 : ℤ) : ℂ) * z / ((π / 2 : ℝ) : ℂ) = -4 * I * z := by
    push_cast; field_simp; ring
  rw [e1, e2]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, exp_zero, mul_one]
  ring

/-! ## The two-mirror witness -/

/-- **Qiu's `lem:two-mirrors` data** for a pair of fourth-harmonic coefficients: smooth Gram
realizations `v_P, v_Q` (kernels `g_P(x + y)`, `g_Q(x + y)` on `(-r, r)²`) and a bounded `S` with
`⟪v_P(-u), S v_Q(u)⟫ = c₄ e^{4iu} + c₋₄ e^{-4iu}`. -/
def TwoMirrorWitness (c₄ cm₄ : ℂ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (vP vQ : ℝ → E) (r : ℝ) (gP gQ : ℝ → ℂ) (S : E →L[ℂ] E),
    ContDiff ℝ ∞ vP ∧ ContDiff ℝ ∞ vQ ∧ 0 < r ∧
    (∀ x y : ℝ, |x| < r → |y| < r → @inner ℂ _ _ (vP x) (vP y) = gP (x + y)) ∧
    (∀ x y : ℝ, |x| < r → |y| < r → @inner ℂ _ _ (vQ x) (vQ y) = gQ (x + y)) ∧
    ∀ u : ℝ, |u| < r →
      @inner ℂ _ _ (vP (-u)) (S (vQ u)) = c₄ * exp (4 * I * u) + cm₄ * exp (-4 * I * u)

/-- The witness forces both fourth harmonics to vanish (`TwoMirrors.two_mirror_of_smooth`). -/
theorem TwoMirrorWitness.eq_zero {c₄ cm₄ : ℂ} (h : TwoMirrorWitness c₄ cm₄) :
    c₄ = 0 ∧ cm₄ = 0 := by
  obtain ⟨E, i1, i2, i3, vP, vQ, r, gP, gQ, S, hP, hQ, hr, hGP, hGQ, hmix⟩ := h
  exact TwoMirrors.two_mirror_of_smooth hP hQ hr hGP hGQ S hmix

/-! ## The induction -/

open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ} {R : SiteReflection d} {ρ : RealReflection R}

/-- **Box independence** of a moment functional (`IsMomentLimit.box_indep`). -/
def BoxIndep (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ) : Prop :=
  ∀ (k : ℕ) (A A' : Fin k → ℕ), (∀ i, A i ≤ A' i) → (∀ i, 1 ≤ A i) →
    ∀ f : Fin k → (Fin d → ℝ) → ℝ, (∀ i, Continuous (f i)) → (∀ i, SupportedIn (A i : ℝ) (f i)) →
      M k A f = M k A' f

/-- **Band form at order `k`**: the angular function of every internally separated tuple has
only the frequencies `0, ±4` (Qiu `eq:band`, moment form). The identity is asked at EVERY angle,
in the doubled box `2N` (which holds every rotated test, `ChartRot.bound`): restricting to the
angles where the rotated tests stay in the box `N` lets the coefficients be non-unique and makes
`MirrorData` false (a tent at `0` in box `1` only allows `sin θ cos θ = 0`). -/
def BandSep (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ) (C : ChartRot ρ)
    (k : ℕ) : Prop :=
  ∀ (N : ℕ) (h : Fin k → (Fin d → ℝ) → ℝ), 1 ≤ N → (∀ i, Continuous (h i)) →
    (∀ i, SupportedIn (N : ℝ) (h i)) →
    Pairwise (fun i j => Disjoint (tsupport (h i)) (tsupport (h j))) →
    ∃ c0 c4 cm4 : ℂ, ∀ θ : ℝ,
      ((M k (fun _ => 2 * N) (fun i => h i ∘ C.rot θ) : ℝ) : ℂ) =
        c0 + c4 * exp (4 * I * θ) + cm4 * exp (-4 * I * θ)

/-- **Two-mirror data at order `k`**: every band representation of an internally separated
tuple comes with a `TwoMirrorWitness` for its fourth harmonics (Qiu `lem:two-mirrors`, proof:
Gram realizations of the kernels `K_0`, `K_{π/4}`, translation, permutation and density). -/
def MirrorData (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ) (C : ChartRot ρ)
    (k : ℕ) : Prop :=
  ∀ (N : ℕ) (h : Fin k → (Fin d → ℝ) → ℝ), 1 ≤ N → (∀ i, Continuous (h i)) →
    (∀ i, SupportedIn (N : ℝ) (h i)) →
    Pairwise (fun i j => Disjoint (tsupport (h i)) (tsupport (h j))) →
    ∀ c0 c4 cm4 : ℂ, (∀ θ : ℝ,
      ((M k (fun _ => 2 * N) (fun i => h i ∘ C.rot θ) : ℝ) : ℂ) =
        c0 + c4 * exp (4 * I * θ) + cm4 * exp (-4 * I * θ)) →
    TwoMirrorWitness c4 cm4

/-- Qiu's `μ = π/(2 a₁) = 6/5` (`a₁ = 5π/12`); only `μ < 2` is used. -/
noncomputable def qiuμ : ℝ := 6 / 5

theorem qiuμ_lt_two : qiuμ < 2 := by norm_num [qiuμ]

/-- **The named inputs of the angular induction** for one chart rotation `C`, relative to given
configuration families: `ιo m` (order `2m+1`, angular functions `Qo m c`) and `ιe m` (order
`2m+2`, angular functions `Qe m c`).

The families are PARAMETERS, not fields: with free families the inputs have no fixed content
(`ιo m := Empty` makes `extConst` the whole odd-order theorem). The headline instantiates them
with Qiu's line configurations and `lineQ` / `Q_g` (`AngularPinned.PinnedInputs`). -/
structure AngularInputs (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
    (C : ChartRot ρ) (ιo ιe : ℕ → Type) (Qo : (m : ℕ) → ιo m → ℝ → ℂ)
    (Qe : (m : ℕ) → ιe m → ℝ → ℂ) : Prop where
  /-- **eq.(one)** at order `2m+1`, from rotation invariance at order `m + m` only, in the output
  shape of `TruncatedCharts.eq_one_of_truncations` (#1195), at Qiu's rate `2μ`, `μ = 6/5`. -/
  eqOne : ∀ m : ℕ, RotInvariantSep M C.rot (m + m) → ∀ c : ιo m,
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Qo m c x) ∧
      ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ ContourGrowth F (2 * qiuμ) Y
  /-- **eq.(two)** at order `2m+2`, from rotation invariance at order `m + m` only, in the output
  shape of `TruncatedEvenLawReal.eq_two_of_lawPolar_sepTwo` (#1192), at rate `4μ`. -/
  eqTwo : ∀ m : ℕ, RotInvariantSep M C.rot (m + m) → ∀ c : ιe m,
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Qe m c x) ∧
      ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ ContourGrowth F (4 * qiuμ) Y
  /-- Cubic symmetry: real period `π/2` (odd orders). -/
  perOdd : ∀ m c (x : ℝ), Qo m c (x + π / 2) = Qo m c x
  /-- Cubic symmetry: real period `π/2` (even orders). -/
  perEven : ∀ m c (x : ℝ), Qe m c (x + π / 2) = Qe m c x
  /-- Odd orders: constant line functions give rotation invariance of all separated tuples. -/
  extConst : ∀ m : ℕ, (∀ c : ιo m, ∀ x : ℝ, Qo m c x = Qo m c 0) →
    RotInvariantSep M C.rot (2 * m + 1)
  /-- Even orders: band-form line functions give band form for all separated tuples. -/
  extBand : ∀ m : ℕ, (∀ c : ιe m, ∃ c0 c4 cm4 : ℂ, ∀ x : ℝ,
      Qe m c x = c0 + c4 * exp (4 * I * x) + cm4 * exp (-4 * I * x)) →
    BandSep M C (2 * m + 2)
  /-- Two-mirror data at every even order, from the band form at that order (the hypothesis of
  Qiu's `lem:two-mirrors`; his Gram kernels need the band form of the reflected tuples). -/
  mirror : ∀ m : ℕ, BandSep M C (2 * m + 2) → MirrorData M C (2 * m + 2)

variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ}

/-- Order zero: there is nothing to rotate. -/
theorem rotInvariantSep_zero (rot : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) :
    RotInvariantSep M rot 0 := by
  intro N h θ _ _ _ _ _
  congr 1
  funext i
  exact i.elim0

/-- Disjointness of supports transfers along the chart rotation. -/
theorem disjoint_of_rot (C : ChartRot ρ) {k : ℕ} {h : Fin k → (Fin d → ℝ) → ℝ} (θ : ℝ)
    (hdis : Pairwise (fun i j => Disjoint (tsupport (h i ∘ C.rot θ)) (tsupport (h j ∘ C.rot θ)))) :
    Pairwise (fun i j => Disjoint (tsupport (h i)) (tsupport (h j))) := by
  intro i j hij
  have e : ∀ l, h l = (h l ∘ C.rot θ) ∘ C.rot (-θ) := fun l => by
    funext z; simp [C.add, C.zero]
  rw [e i, e j]
  exact ((hdis hij).preimage _).mono (tsupport_comp_subset_preimage _ (C.continuous_rot _))
    (tsupport_comp_subset_preimage _ (C.continuous_rot _))

/-- **Band form with vanishing fourth harmonics is rotation invariance** (box independence
moves the doubled box back to `N`). -/
theorem rotInvariantSep_of_band (C : ChartRot ρ) (hbox : BoxIndep M) {k : ℕ} (hb : BandSep M C k)
    (hm : MirrorData M C k) : RotInvariantSep M C.rot k := by
  intro N h θ hN hc hs hsθ hdis
  have hdis0 := disjoint_of_rot C θ hdis
  obtain ⟨c0, c4, cm4, hband⟩ := hb N h hN hc hs hdis0
  obtain ⟨h4, hm4⟩ := (hm N h hN hc hs hdis0 c0 c4 cm4 hband).eq_zero
  have hθ := hband θ
  have h0 := hband 0
  have e0 : (fun i => h i ∘ C.rot 0) = h := by funext i z; simp [C.zero]
  rw [e0] at h0
  have e1 : ((M k (fun _ => 2 * N) (fun i => h i ∘ C.rot θ) : ℝ) : ℂ) = c0 := by
    rw [hθ, h4, hm4]; simp
  have e2 : ((M k (fun _ => 2 * N) h : ℝ) : ℂ) = c0 := by rw [h0, h4, hm4]; simp
  have hle : ∀ _ : Fin k, N ≤ 2 * N := fun _ => by omega
  rw [hbox k _ _ hle (fun _ => hN) _ (fun i => (hc i).comp (C.continuous_rot θ)) hsθ,
    hbox k _ _ hle (fun _ => hN) _ hc hs]
  exact_mod_cast e1.trans e2.symm

/-- **The angular induction** (Qiu `sec:ang`): rotation invariance of the separated limit
moments at every order, for the chart rotation `C`, from the named inputs. -/
theorem rotInvariantSep_all (C : ChartRot ρ) {ιo ιe : ℕ → Type} {Qo : (m : ℕ) → ιo m → ℝ → ℂ}
    {Qe : (m : ℕ) → ιe m → ℝ → ℂ} (hbox : BoxIndep M) (A : AngularInputs M C ιo ιe Qo Qe) :
    ∀ k, RotInvariantSep M C.rot k := by
  have hμ := qiuμ_lt_two
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · -- even order `2m`
      rcases m with _ | m
      · exact rotInvariantSep_zero _
      · have hk : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [hk]
        have hIH : RotInvariantSep M C.rot (m + m) := ih (m + m) (by omega)
        have hb : BandSep M C (2 * m + 2) := A.extBand m fun c => by
          obtain ⟨F, hF, hFQ, Y, hY, hg⟩ := A.eqTwo m hIH c
          have hper : ∀ x : ℝ, F (x + (π / 2 : ℝ)) = F x := fun x => by
            have := A.perEven m c x
            rw [← hFQ, ← hFQ] at this; rw [← ofReal_add]; exact this
          obtain ⟨c0, c4, cm4, hb⟩ := eq_band_of_contour hF hper hY hg (by linarith)
          exact ⟨c0, c4, cm4, fun x => by rw [← hFQ]; exact hb x⟩
        exact rotInvariantSep_of_band C hbox hb (A.mirror m hb)
    · -- odd order `2m + 1`
      have hIH : RotInvariantSep M C.rot (m + m) := ih (m + m) (by omega)
      refine A.extConst m fun c x => ?_
      obtain ⟨F, hF, hFQ, Y, hY, hg⟩ := A.eqOne m hIH c
      have hper : ∀ x : ℝ, F (x + (π / 2 : ℝ)) = F x := fun x => by
        have := A.perOdd m c x
        rw [← hFQ, ← hFQ] at this; rw [← ofReal_add]; exact this
      have hc := eq_const_of_contour hF hper hY hg (by linarith)
      rw [← hFQ, ← hFQ]
      simpa using hc x

end StatMech.Ising.Scaling.AngularInduction
