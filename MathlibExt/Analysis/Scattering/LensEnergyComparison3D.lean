/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D

/-!
# Energy comparison for short chords (`BR-NL` rung `A1b-E`)

Step E of br-nl/a1/A1B_PAPER.md. Let `η` be a unit `G`-geodesic on `[-T, T]` and `γ` any `C¹`
curve in the closed ball with the same end points. Along the EUCLIDEAN homotopy
`σ_s = η + s (γ - η)` the energy has zero first variation at `s = 0` (`η` is a geodesic, the ends
are fixed) and second variation at least `c₀ ‖V'‖² - O(T) ‖V'‖²` (`V = γ - η`, Poincaré
`‖V‖² ≤ 2T ∫ ‖V'‖²`). So for `T` small, `∫ G(η)(η', η') ≤ ∫ G(γ)(γ', γ')`
(`energy_comparison`), and `2T ≤ ∫ G(γ)(γ', γ')` in the unit-speed case
(`energy_comparison_unit`). No minimization of chords and no convexity is used.

The second variation is taken pointwise in `t` (`second_variation_pointwise`, a Taylor floor in
`s`), then integrated, so no differentiation under the integral sign is needed. Metric
coefficients are handled as the scalar functions `coef G p q = fun y => G y p q`, since the
instances of triply nested continuous linear maps are not synthesized.

The comparison is classical (Stefanov–Uhlmann 2009; Lassas–Sharafutdinov–Uhlmann 2003; as used by
Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021)). Nothing here is new mathematics.
-/

open Set MeasureTheory intervalIntegral Filter Topology

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensEnergyComparison3D

open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Cauchy–Schwarz on an interval: `(∫ a)² ≤ (y - x) ∫ a²`. -/
lemma sq_intervalIntegral_le {a : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (ha : ContinuousOn a (Icc x y)) :
    (∫ s in x..y, a s) ^ 2 ≤ (y - x) * ∫ s in x..y, a s ^ 2 := by
  have hu : uIcc x y = Icc x y := uIcc_of_le hxy
  have hai : IntervalIntegrable a volume x y := (hu ▸ ha).intervalIntegrable
  have ha2 : IntervalIntegrable (fun s => a s ^ 2) volume x y :=
    (hu ▸ (ha.pow 2)).intervalIntegrable
  set I := ∫ s in x..y, a s
  set J := ∫ s in x..y, a s ^ 2
  have key : ∀ l : ℝ, 0 ≤ J - 2 * l * I + l ^ 2 * (y - x) := fun l => by
    have h0 : 0 ≤ ∫ s in x..y, (a s - l) ^ 2 :=
      integral_nonneg hxy fun s _ => sq_nonneg _
    have e : (fun s => (a s - l) ^ 2) = fun s => (a s ^ 2 - (2 * l) * a s) + l ^ 2 := by
      funext s; ring
    rw [e, integral_add (ha2.sub (hai.const_mul _)) intervalIntegrable_const,
      integral_sub ha2 (hai.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at h0
    linarith
  rcases hxy.eq_or_lt with h | h
  · subst h; simp [I]
  · have hL : 0 < y - x := sub_pos.2 h
    have := key (I / (y - x))
    have e : J - 2 * (I / (y - x)) * I + (I / (y - x)) ^ 2 * (y - x) = J - I ^ 2 / (y - x) := by
      field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hL] at this
    linarith

/-- Poincaré bound for a `C¹` curve vanishing at the start of `[-T, T]`. -/
lemma poincare_point {V V' : ℝ → 𝔼} {T : ℝ} (hT : 0 < T)
    (hV : ∀ t ∈ Icc (-T) T, HasDerivWithinAt V (V' t) (Icc (-T) T) t)
    (hV' : ContinuousOn V' (Icc (-T) T)) (h0 : V (-T) = 0) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ‖V t‖ ^ 2 ≤ 2 * T * ∫ s in (-T)..T, ‖V' s‖ ^ 2 := by
  have hsub : Icc (-T) t ⊆ Icc (-T) T := Icc_subset_Icc le_rfl ht.2
  have hcont : ContinuousOn V (Icc (-T) t) := fun s hs =>
    ((hV s (hsub hs)).continuousWithinAt).mono hsub
  have hint : IntervalIntegrable V' volume (-T) t :=
    ((uIcc_of_le ht.1).symm ▸ hV'.mono hsub).intervalIntegrable
  have hftc : ∫ s in (-T)..t, V' s = V t - V (-T) :=
    integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont (fun s hs =>
      (hV s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2, ht.2]))) hint
  rw [h0, sub_zero] at hftc
  have hn : ‖V t‖ ≤ ∫ s in (-T)..t, ‖V' s‖ := by
    rw [← hftc]; exact norm_integral_le_integral_norm ht.1
  have hnc : ContinuousOn (fun s => ‖V' s‖) (Icc (-T) t) := (hV'.mono hsub).norm
  have hcs := sq_intervalIntegral_le ht.1 hnc
  have hmono : ∫ s in (-T)..t, ‖V' s‖ ^ 2 ≤ ∫ s in (-T)..T, ‖V' s‖ ^ 2 := by
    refine integral_mono_interval le_rfl ht.1 ht.2 (Filter.Eventually.of_forall
      fun s => sq_nonneg _) ?_
    exact ((uIcc_of_le (by linarith : -T ≤ T)).symm ▸ hV'.norm.pow 2).intervalIntegrable
  have hI0 : 0 ≤ ∫ s in (-T)..t, ‖V' s‖ := integral_nonneg ht.1 fun s _ => norm_nonneg _
  have hJ0 : 0 ≤ ∫ s in (-T)..t, ‖V' s‖ ^ 2 := integral_nonneg ht.1 fun s _ => sq_nonneg _
  calc ‖V t‖ ^ 2 ≤ (∫ s in (-T)..t, ‖V' s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ (t - -T) * ∫ s in (-T)..t, ‖V' s‖ ^ 2 := hcs
    _ ≤ 2 * T * ∫ s in (-T)..T, ‖V' s‖ ^ 2 := by
      apply mul_le_mul (by linarith [ht.2]) hmono hJ0 (by linarith)

/-- One-variable Taylor floor: `φ'' ≥ m` on `[0, 1]` gives `φ 1 ≥ φ 0 + φ' 0 + m / 2`. -/
lemma taylor_floor {φ φ' φ'' : ℝ → ℝ} {m : ℝ} (h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s) (hm : ∀ s ∈ Icc (0 : ℝ) 1, m ≤ φ'' s) :
    φ 0 + φ' 0 + m / 2 ≤ φ 1 := by
  have dψ' : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => φ' r - φ' 0 - m * r) (φ'' r - m) r := fun r hr =>
    (((h2 r hr).sub_const (φ' 0)).sub ((hasDerivAt_id' r).const_mul m)).congr_deriv (by ring)
  have hψ' : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ φ' s - φ' 0 - m * s := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst h; simp
    have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs.2
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun r => φ' r - φ' 0 - m * r)
      (fun r => φ'' r - m) h (fun r hr => (dψ' r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr => dψ' r (hsub (Ioo_subset_Icc_self hr)))
    have hc' := hm c (hsub (Ioo_subset_Icc_self hc))
    have e : φ' s - φ' 0 - m * s = (φ'' c - m) * s := by
      rw [hcd]; field_simp; ring
    rw [e]; exact mul_nonneg (by linarith) h.le
  have dψ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => φ r - φ 0 - r * φ' 0 - m / 2 * r ^ 2)
      (φ' r - φ' 0 - m * r) r := fun r hr =>
    ((((h1 r hr).sub_const (φ 0)).sub ((hasDerivAt_id' r).mul_const (φ' 0))).sub
      (((hasDerivAt_id' r).pow 2).const_mul (m / 2))).congr_deriv (by ring)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope
    (fun r => φ r - φ 0 - r * φ' 0 - m / 2 * r ^ 2) (fun r => φ' r - φ' 0 - m * r)
    (zero_lt_one' ℝ) (fun r hr => (dψ r hr).continuousAt.continuousWithinAt)
    (fun r hr => dψ r (Ioo_subset_Icc_self hr))
  have := hψ' c (Ioo_subset_Icc_self hc)
  rw [hcd] at this
  norm_num at this
  linarith


/-- The scalar coefficient `y ↦ G y p q` of a metric field. -/
def coef (G : Form3D) (p q : 𝔼) : 𝔼 → ℝ := fun y => G y p q

/-- First and second derivatives of `s ↦ f (a + s V)` for a scalar `C²` function. -/
lemma line_derivs {f : 𝔼 → ℝ} {a V : 𝔼} {s : ℝ} (h1 : DifferentiableAt ℝ f (a + s • V))
    (h2 : DifferentiableAt ℝ (fderiv ℝ f) (a + s • V)) :
    HasDerivAt (fun r : ℝ => f (a + r • V)) (fderiv ℝ f (a + s • V) V) s ∧
      HasDerivAt (fun r : ℝ => fderiv ℝ f (a + r • V) V)
        (fderiv ℝ (fderiv ℝ f) (a + s • V) V V) s := by
  have dpos : HasDerivAt (fun r : ℝ => a + r • V) V s := by
    simpa using ((hasDerivAt_id' s).smul_const V).const_add a
  have h := h2.hasFDerivAt.comp_hasDerivAt s dpos
  have h3 := h.clm_apply (hasDerivAt_const s V)
  exact ⟨h1.hasFDerivAt.comp_hasDerivAt s dpos, h3.congr_deriv (by rw [map_zero, add_zero])⟩

/-- **Pointwise second variation along the straight homotopy** `s ↦ (a + sV, a' + sW)`:
`G(a+V)(a'+W, a'+W) ≥ G a (a', a') + [first variation] + m / 2`. -/
lemma second_variation_pointwise {G : Form3D} {R c₀ M M₂ B : ℝ}
    (hf : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R, DifferentiableAt ℝ (coef G p q) x)
    (hf1 : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      DifferentiableAt ℝ (fderiv ℝ (coef G p q)) x)
    (hc : CoerciveOnBall G c₀ R)
    (hM : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef G p q) x‖ ≤ M * ‖p‖ * ‖q‖)
    (hM₂ : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (fderiv ℝ (coef G p q)) x‖ ≤ M₂ * ‖p‖ * ‖q‖)
    {a V a' W : 𝔼} (ha : a ∈ Metric.closedBall (0 : 𝔼) R)
    (hb : a + V ∈ Metric.closedBall (0 : 𝔼) R) (hw : ‖a'‖ ≤ B) (hw' : ‖a' + W‖ ≤ B) :
    G a a' a' + (fderiv ℝ (coef G a' a') a V + G a a' W + G a W a') +
        (2 * c₀ * ‖W‖ ^ 2 - 12 * M * B * ‖V‖ * ‖W‖ - 9 * M₂ * B ^ 2 * ‖V‖ ^ 2) / 2 ≤
      G (a + V) (a' + W) (a' + W) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hw
  have hWB : ‖W‖ ≤ 2 * B := by
    have : W = (a' + W) - a' := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have hσ : ∀ s ∈ Icc (0 : ℝ) 1, a + s • V ∈ Metric.closedBall (0 : 𝔼) R := fun s hs => by
    have := (convex_closedBall (0 : 𝔼) R).add_smul_mem ha (by simpa using hb) hs
    simpa using this
  -- coefficient functions along the line
  let k : 𝔼 → 𝔼 → ℝ → ℝ := fun p q r => coef G p q (a + r • V)
  let k' : 𝔼 → 𝔼 → ℝ → ℝ := fun p q r => fderiv ℝ (coef G p q) (a + r • V) V
  let k'' : 𝔼 → 𝔼 → ℝ → ℝ := fun p q r => fderiv ℝ (fderiv ℝ (coef G p q)) (a + r • V) V V
  have dk : ∀ p q, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (k p q) (k' p q s) s ∧
      HasDerivAt (k' p q) (k'' p q s) s := fun p q s hs =>
    line_derivs (hf p q _ (hσ s hs)) (hf1 p q _ (hσ s hs))
  -- φ s = G(σ s)(a' + sW)(a' + sW), expanded bilinearly
  let φ : ℝ → ℝ := fun r => k a' a' r + r * (k a' W r + k W a' r) + r ^ 2 * k W W r
  let φ' : ℝ → ℝ := fun r => k' a' a' r + (k a' W r + k W a' r) + r * (k' a' W r + k' W a' r) +
    2 * r * k W W r + r ^ 2 * k' W W r
  let φ'' : ℝ → ℝ := fun r => k'' a' a' r + 2 * (k' a' W r + k' W a' r) +
    r * (k'' a' W r + k'' W a' r) + 2 * k W W r + 4 * r * k' W W r + r ^ 2 * k'' W W r
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs => by
    have := ((dk a' a' s hs).1.add (((hasDerivAt_id' s).mul
      ((dk a' W s hs).1.add (dk W a' s hs).1)))).add
        ((hasDerivAt_pow 2 s).mul (dk W W s hs).1)
    exact this.congr_deriv (by simp only [φ', Pi.add_apply]; push_cast; ring)
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s := fun s hs => by
    have := (((((dk a' a' s hs).2.add ((dk a' W s hs).1.add (dk W a' s hs).1)).add
      ((hasDerivAt_id' s).mul ((dk a' W s hs).2.add (dk W a' s hs).2))).add
        (((hasDerivAt_id' s).const_mul 2).mul (dk W W s hs).1)).add
          ((hasDerivAt_pow 2 s).mul (dk W W s hs).2))
    exact this.congr_deriv (by simp only [φ'', Pi.add_apply]; push_cast; ring)
  have hm : ∀ s ∈ Icc (0 : ℝ) 1,
      2 * c₀ * ‖W‖ ^ 2 - 12 * M * B * ‖V‖ * ‖W‖ - 9 * M₂ * B ^ 2 * ‖V‖ ^ 2 ≤ φ'' s := by
    intro s hs
    have hx := hσ s hs
    have b1 : ∀ p q, |k' p q s| ≤ M * ‖p‖ * ‖q‖ * ‖V‖ := fun p q => by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (coef G p q) _).le_opNorm V).trans (by gcongr; exact hM p q _ hx)
    have b2 : ∀ p q, |k'' p q s| ≤ M₂ * ‖p‖ * ‖q‖ * ‖V‖ * ‖V‖ := fun p q => by
      rw [← Real.norm_eq_abs]
      calc ‖k'' p q s‖ ≤ ‖fderiv ℝ (fderiv ℝ (coef G p q)) (a + s • V) V‖ * ‖V‖ :=
            (fderiv ℝ (fderiv ℝ (coef G p q)) (a + s • V) V).le_opNorm V
        _ ≤ ‖fderiv ℝ (fderiv ℝ (coef G p q)) (a + s • V)‖ * ‖V‖ * ‖V‖ := by
            gcongr; exact (fderiv ℝ (fderiv ℝ (coef G p q)) (a + s • V)).le_opNorm V
        _ ≤ M₂ * ‖p‖ * ‖q‖ * ‖V‖ * ‖V‖ := by gcongr; exact hM₂ p q _ hx
    have hco : c₀ * ‖W‖ ^ 2 ≤ k W W s := hc.2 _ (by simpa using hx) W
    have hM0 : 0 ≤ M := by
      have := (norm_nonneg _).trans (hM (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) _ hx)
      simpa using this
    have hM₂0 : 0 ≤ M₂ := by
      have := (ContinuousLinearMap.opNorm_nonneg _).trans (hM₂ (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) _ hx)
      simpa using this
    have hs0 := hs.1
    have hs1 := hs.2
    have nV := norm_nonneg V
    have nW := norm_nonneg W
    have na := norm_nonneg a'
    have e1 := (abs_le.1 (b1 a' W)).1
    have e2 := (abs_le.1 (b1 W a')).1
    have e3 := (abs_le.1 (b1 W W)).1
    have f1 := (abs_le.1 (b2 a' a')).1
    have f2 := (abs_le.1 (b2 a' W)).1
    have f3 := (abs_le.1 (b2 W a')).1
    have f4 := (abs_le.1 (b2 W W)).1
    -- crude bounds with ‖a'‖ ≤ B, ‖W‖ ≤ 2B, s ∈ [0,1]
    have c1 : M * ‖a'‖ * ‖W‖ * ‖V‖ ≤ M * B * ‖W‖ * ‖V‖ := by gcongr
    have c2 : s * (M * ‖W‖ * ‖W‖ * ‖V‖) ≤ M * (2 * B) * ‖W‖ * ‖V‖ := by
      calc _ ≤ 1 * (M * ‖W‖ * ‖W‖ * ‖V‖) := by gcongr
        _ ≤ _ := by rw [one_mul]; gcongr
    have d1 : M₂ * ‖a'‖ * ‖a'‖ * ‖V‖ * ‖V‖ ≤ M₂ * B * B * ‖V‖ * ‖V‖ := by gcongr
    have d2 : s * (M₂ * ‖a'‖ * ‖W‖ * ‖V‖ * ‖V‖) ≤ M₂ * B * (2 * B) * ‖V‖ * ‖V‖ := by
      calc _ ≤ 1 * (M₂ * ‖a'‖ * ‖W‖ * ‖V‖ * ‖V‖) := by gcongr
        _ ≤ _ := by rw [one_mul]; gcongr
    have d3 : s ^ 2 * (M₂ * ‖W‖ * ‖W‖ * ‖V‖ * ‖V‖) ≤ M₂ * (2 * B) * (2 * B) * ‖V‖ * ‖V‖ := by
      calc _ ≤ 1 * (M₂ * ‖W‖ * ‖W‖ * ‖V‖ * ‖V‖) := by
            gcongr; exact pow_le_one₀ hs0 hs1
        _ ≤ _ := by rw [one_mul]; gcongr
    have g2 : s * -(M₂ * ‖a'‖ * ‖W‖ * ‖V‖ * ‖V‖) ≤ s * (k'' a' W s) :=
      mul_le_mul_of_nonneg_left f2 hs0
    have g3 : s * -(M₂ * ‖W‖ * ‖a'‖ * ‖V‖ * ‖V‖) ≤ s * (k'' W a' s) :=
      mul_le_mul_of_nonneg_left f3 hs0
    have g4 : s ^ 2 * -(M₂ * ‖W‖ * ‖W‖ * ‖V‖ * ‖V‖) ≤ s ^ 2 * (k'' W W s) :=
      mul_le_mul_of_nonneg_left f4 (sq_nonneg s)
    have g5 : s * -(M * ‖W‖ * ‖W‖ * ‖V‖) ≤ s * k' W W s := mul_le_mul_of_nonneg_left e3 hs0
    have sym3 : M₂ * ‖W‖ * ‖a'‖ * ‖V‖ * ‖V‖ = M₂ * ‖a'‖ * ‖W‖ * ‖V‖ * ‖V‖ := by ring
    have sym1 : M * ‖W‖ * ‖a'‖ * ‖V‖ = M * ‖a'‖ * ‖W‖ * ‖V‖ := by ring
    have hφ : φ'' s = k'' a' a' s + 2 * (k' a' W s + k' W a' s) +
        s * k'' a' W s + s * k'' W a' s + 2 * k W W s + 4 * (s * k' W W s) +
          s ^ 2 * k'' W W s := by simp only [φ'']; ring
    rw [hφ]
    linarith
  have hT := taylor_floor h1 h2 hm
  have e0 : φ 0 = G a a' a' := by simp [φ, k, coef]
  have e1 : φ 1 = G (a + V) (a' + W) (a' + W) := by
    simp only [φ, k, coef, one_smul, one_mul, one_pow, map_add, add_apply]
    ring
  have e2 : φ' 0 = fderiv ℝ (coef G a' a') a V + G a a' W + G a W a' := by
    simp [φ', k', k, coef, add_assoc]
  rw [e0, e1, e2] at hT
  linarith


/-- Product rule for `t ↦ G(γ t)(u t, w t)` within any set `S`. -/
lemma hasDerivWithinAt_form_eval {G : Form3D} {DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ}
    {γ γ' u u' w w' : ℝ → 𝔼} {S : Set ℝ} {t : ℝ}
    (hd : ∀ a b : 𝔼, HasFDerivAt (coef G a b) (DG (γ t) a b) (γ t))
    (hc : ContinuousWithinAt (fun s => G (γ s)) S t)
    (hγ_d : HasDerivWithinAt γ (γ' t) S t)
    (hu_d : HasDerivWithinAt u (u' t) S t)
    (hw_d : HasDerivWithinAt w (w' t) S t) :
    HasDerivWithinAt (fun s => G (γ s) (u s) (w s))
      (DG (γ t) (u t) (w t) (γ' t) + G (γ t) (u' t) (w t) + G (γ t) (u t) (w' t)) S t := by
  have h1 : HasDerivWithinAt (fun s => G (γ s) (u t) (w t))
      (DG (γ t) (u t) (w t) (γ' t)) S t :=
    (hd (u t) (w t)).comp_hasDerivWithinAt t hγ_d
  have hsub : 𝓝[S \ {t}] t ≤ 𝓝[S] t := nhdsWithin_mono t Set.sdiff_subset
  have hg_t : Tendsto (fun s => G (γ s)) (𝓝[S \ {t}] t) (𝓝 (G (γ t))) :=
    hc.tendsto.mono_left hsub
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h2 : Tendsto (fun s => (s - t)⁻¹ * G (γ s) (u s - u t) (w t))
      (𝓝[S \ {t}] t) (𝓝 (G (γ t) (u' t) (w t))) := by
    have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hu_d
    have h1_t : Tendsto (fun s => G (γ s) (slope u t s)) (𝓝[S \ {t}] t)
        (𝓝 (G (γ t) (u' t))) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := 𝔼 →L[ℝ] ℝ)).continuous.tendsto _).comp
        (hg_t.prodMk_nhds hsl)
    have := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds (tendsto_const_nhds (x := w t)))
    refine this.congr fun s => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  have h3 : Tendsto (fun s => (s - t)⁻¹ * G (γ s) (u s) (w s - w t))
      (𝓝[S \ {t}] t) (𝓝 (G (γ t) (u t) (w' t))) := by
    have hu_t : Tendsto u (𝓝[S \ {t}] t) (𝓝 (u t)) :=
      hu_d.continuousWithinAt.tendsto.mono_left hsub
    have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hw_d
    have h1_t : Tendsto (fun s => G (γ s) (u s)) (𝓝[S \ {t}] t) (𝓝 (G (γ t) (u t))) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := 𝔼 →L[ℝ] ℝ)).continuous.tendsto _).comp
        (hg_t.prodMk_nhds hu_t)
    have := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds hsl)
    refine this.congr fun s => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  have h1' := hasDerivWithinAt_iff_tendsto_slope.1 h1
  refine ((h1'.add h2).add h3).congr fun s => ?_
  simp only [slope_def_field, map_sub, sub_apply]
  ring

/-- **First variation vanishes at a geodesic** (rung E4): for a `G`-geodesic `η` on `[-T, T]`
and a `C¹` variation field `V` vanishing at both ends, the first variation of the energy
`∫ G(η + V)(η' + V', η' + V')` is zero. -/
lemma first_variation_zero {G : Form3D} {DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ}
    {η η' η'' V V' : ℝ → 𝔼} {r₀ R T : ℝ}
    (hgeo : IsUnitShellGeodesic3D G DG η η' η'' r₀ R T)
    (hsym : ∀ t ∈ Icc (-T) T, ∀ a b : 𝔼, G (η t) a b = G (η t) b a)
    (hd : ∀ t ∈ Icc (-T) T, ∀ a b : 𝔼, HasFDerivAt (coef G a b) (DG (η t) a b) (η t))
    (hc : ContinuousOn (fun t => G (η t)) (Icc (-T) T))
    (hV : ∀ t ∈ Icc (-T) T, HasDerivWithinAt V (V' t) (Icc (-T) T) t)
    (hV'c : ContinuousOn V' (Icc (-T) T))
    (hDGi : IntervalIntegrable (fun t => DG (η t) (η' t) (η' t) (V t)) volume (-T) T)
    (h0 : V (-T) = 0) (h1 : V T = 0) :
    ∫ t in (-T)..T, (DG (η t) (η' t) (η' t) (V t) + G (η t) (η' t) (V' t)
      + G (η t) (V' t) (η' t)) = 0 := by
  have hT : -T ≤ T := by linarith [hgeo.hτ]
  have hη'c : ContinuousOn η' (Icc (-T) T) := fun t ht =>
    (hgeo.hasDeriv_γ' t ht).continuousWithinAt
  have hF : ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun s => G (η s) (η' s) (V s))
      (G (η t) (η' t) (V' t) + (1 / 2) * DG (η t) (η' t) (η' t) (V t)) (Icc (-T) T) t := by
    intro t ht
    have h := hasDerivWithinAt_form_eval (hd t ht) (hc t ht) (hgeo.hasDeriv_γ t ht)
      (hgeo.hasDeriv_γ' t ht) (hV t ht)
    have hode := hgeo.ode t ht (V t)
    simp only [koszulForm] at hode
    convert h using 1
    linarith
  have hcongr : EqOn (fun t => DG (η t) (η' t) (η' t) (V t)
      + G (η t) (η' t) (V' t) + G (η t) (V' t) (η' t))
      (fun t => 2 * (G (η t) (η' t) (V' t) + (1 / 2) * DG (η t) (η' t) (η' t) (V t)))
      (uIcc (-T) T) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp only
    rw [hsym t ht (V' t) (η' t)]
    ring
  rw [integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hi : IntervalIntegrable (fun t => G (η t) (η' t) (V' t)) volume (-T) T :=
    ((hc.clm_apply hη'c).clm_apply hV'c).intervalIntegrable_of_Icc hT
  rw [integral_eq_sub_of_hasDerivAt_of_le hT (fun t ht => (hF t ht).continuousWithinAt)
    (fun t ht => (hF t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hi.add (hDGi.const_mul _))]
  simp [h0, h1]

/-- **Energy comparison along the Euclidean homotopy** (rung E5): a curve `γ` with the same end
points as the `G`-geodesic `η` has at least its `G`-energy, once `T` is small against the
coercivity constant. Only end points are compared: no minimization, no convexity. -/
theorem energy_comparison {G : Form3D} {DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ}
    {η η' η'' γ γ' : ℝ → 𝔼} {r₀ R T c₀ M M₂ B : ℝ}
    (hgeo : IsUnitShellGeodesic3D G DG η η' η'' r₀ R T)
    (hsym : ∀ t ∈ Icc (-T) T, ∀ a b : 𝔼, G (η t) a b = G (η t) b a)
    (hd : ∀ t ∈ Icc (-T) T, ∀ a b : 𝔼, HasFDerivAt (coef G a b) (DG (η t) a b) (η t))
    (hcη : ContinuousOn (fun t => G (η t)) (Icc (-T) T))
    (hf : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R, DifferentiableAt ℝ (coef G p q) x)
    (hf1 : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      DifferentiableAt ℝ (fderiv ℝ (coef G p q)) x)
    (hco : CoerciveOnBall G c₀ R)
    (hM : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef G p q) x‖ ≤ M * ‖p‖ * ‖q‖)
    (hM₂ : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (fderiv ℝ (coef G p q)) x‖ ≤ M₂ * ‖p‖ * ‖q‖)
    (hγ : ∀ t ∈ Icc (-T) T, HasDerivWithinAt γ (γ' t) (Icc (-T) T) t)
    (hγ'c : ContinuousOn γ' (Icc (-T) T))
    (hγb : ∀ t ∈ Icc (-T) T, γ t ∈ Metric.closedBall (0 : 𝔼) R)
    (hB : ∀ t ∈ Icc (-T) T, ‖η' t‖ ≤ B ∧ ‖γ' t‖ ≤ B)
    (hlo : γ (-T) = η (-T)) (hhi : γ T = η T)
    (hγi : IntervalIntegrable (fun t => G (γ t) (γ' t) (γ' t)) volume (-T) T)
    (hDGi : IntervalIntegrable (fun t => DG (η t) (η' t) (η' t) (γ t - η t)) volume (-T) T)
    (hsmall : 4 * T ^ 2 * (36 * M ^ 2 * B ^ 2 / c₀ + 9 * M₂ * B ^ 2) ≤ c₀) :
    ∫ t in (-T)..T, G (η t) (η' t) (η' t) ≤ ∫ t in (-T)..T, G (γ t) (γ' t) (γ' t) := by
  have hT0 := hgeo.hτ
  have hT : -T ≤ T := by linarith
  have hc0 := hco.1
  have hM₂0 : 0 ≤ M₂ := by
    have := (ContinuousLinearMap.opNorm_nonneg _).trans (hM₂ (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) _ (shell_subset_ball (hgeo.in_shell T ⟨hT, le_rfl⟩)))
    simpa using this
  set V : ℝ → 𝔼 := fun t => γ t - η t with hVdef
  set W : ℝ → 𝔼 := fun t => γ' t - η' t with hWdef
  have hη'c : ContinuousOn η' (Icc (-T) T) := fun t ht =>
    (hgeo.hasDeriv_γ' t ht).continuousWithinAt
  have hV : ∀ t ∈ Icc (-T) T, HasDerivWithinAt V (W t) (Icc (-T) T) t := fun t ht =>
    (hγ t ht).sub (hgeo.hasDeriv_γ t ht)
  have hWc : ContinuousOn W (Icc (-T) T) := hγ'c.sub hη'c
  have hV0 : V (-T) = 0 := by simp [hVdef, hlo]
  have hV1 : V T = 0 := by simp [hVdef, hhi]
  have hFV := first_variation_zero hgeo hsym hd hcη hV hWc hDGi hV0 hV1
  set P := ∫ s in (-T)..T, ‖W s‖ ^ 2 with hP
  have hP0 : 0 ≤ P := integral_nonneg hT fun s _ => sq_nonneg _
  set K := 36 * M ^ 2 * B ^ 2 / c₀ + 9 * M₂ * B ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set A : ℝ → ℝ := fun t => G (η t) (η' t) (η' t) with hA
  set FV : ℝ → ℝ := fun t => DG (η t) (η' t) (η' t) (V t) + G (η t) (η' t) (W t)
    + G (η t) (W t) (η' t) with hFVdef
  have hAi : IntervalIntegrable A volume (-T) T :=
    ((hcη.clm_apply hη'c).clm_apply hη'c).intervalIntegrable_of_Icc hT
  have hFVi : IntervalIntegrable FV volume (-T) T :=
    (hDGi.add (((hcη.clm_apply hη'c).clm_apply hWc).intervalIntegrable_of_Icc hT)).add
      (((hcη.clm_apply hWc).clm_apply hη'c).intervalIntegrable_of_Icc hT)
  have hW2i : IntervalIntegrable (fun t => ‖W t‖ ^ 2) volume (-T) T :=
    ((hWc.norm).pow 2).intervalIntegrable_of_Icc hT
  -- pointwise lower bound
  have hpt : ∀ t ∈ Icc (-T) T, A t + FV t + (c₀ / 2 * ‖W t‖ ^ 2 - K * T * P) ≤
      G (γ t) (γ' t) (γ' t) := by
    intro t ht
    have hηb : η t ∈ Metric.closedBall (0 : 𝔼) R := shell_subset_ball (hgeo.in_shell t ht)
    have hb : η t + V t ∈ Metric.closedBall (0 : 𝔼) R := by
      simpa [hVdef] using hγb t ht
    have hw' : ‖η' t + W t‖ ≤ B := by simpa [hWdef] using (hB t ht).2
    have h := second_variation_pointwise hf hf1 hco hM hM₂ hηb hb (hB t ht).1 hw'
    rw [(hd t ht _ _).fderiv] at h
    have e1 : η t + V t = γ t := by simp [hVdef]
    have e2 : η' t + W t = γ' t := by simp [hWdef]
    rw [e1, e2] at h
    have hpc := poincare_point hT0 hV hWc hV0 ht
    set v := ‖V t‖
    set w := ‖W t‖
    have hsq : 0 ≤ (c₀ * w - 6 * M * B * v) ^ 2 / c₀ := by positivity
    have hexp : (c₀ * w - 6 * M * B * v) ^ 2 / c₀ =
        c₀ * w ^ 2 - 12 * M * B * v * w + 36 * M ^ 2 * B ^ 2 / c₀ * v ^ 2 := by
      field_simp; ring
    have hKv : K * v ^ 2 ≤ K * (2 * T * P) := mul_le_mul_of_nonneg_left hpc hK0
    simp only [hA, hFVdef]
    nlinarith
  have hLi : IntervalIntegrable (fun t => A t + FV t + (c₀ / 2 * ‖W t‖ ^ 2 - K * T * P))
      volume (-T) T :=
    (hAi.add hFVi).add ((hW2i.const_mul _).sub intervalIntegrable_const)
  have hmono := integral_mono_on hT hLi hγi hpt
  have hFV0 : ∫ t in (-T)..T, FV t = 0 := hFV
  rw [integral_add (hAi.add hFVi) ((hW2i.const_mul _).sub intervalIntegrable_const),
    integral_add hAi hFVi, hFV0, integral_sub (hW2i.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hgap : 0 ≤ c₀ / 2 * P - (T - -T) * (K * T * P) := by
    have : (T - -T) * (K * T * P) = (4 * T ^ 2 * K) * P / 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hsmall hP0
    linarith
  simp only [hA] at hmono
  linarith

/-- Unit-speed form of rung E: `2T ≤ ∫ G(γ)(γ', γ')`. -/
theorem energy_comparison_unit {G : Form3D} {DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ}
    {η η' η'' γ γ' : ℝ → 𝔼} {r₀ R T c₀ M M₂ B : ℝ}
    (hgeo : IsUnitShellGeodesic3D G DG η η' η'' r₀ R T)
    (hsym : ∀ t ∈ Icc (-T) T, ∀ a b : 𝔼, G (η t) a b = G (η t) b a)
    (hd : ∀ t ∈ Icc (-T) T, ∀ a b : 𝔼, HasFDerivAt (coef G a b) (DG (η t) a b) (η t))
    (hcη : ContinuousOn (fun t => G (η t)) (Icc (-T) T))
    (hf : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R, DifferentiableAt ℝ (coef G p q) x)
    (hf1 : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      DifferentiableAt ℝ (fderiv ℝ (coef G p q)) x)
    (hco : CoerciveOnBall G c₀ R)
    (hM : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef G p q) x‖ ≤ M * ‖p‖ * ‖q‖)
    (hM₂ : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (fderiv ℝ (coef G p q)) x‖ ≤ M₂ * ‖p‖ * ‖q‖)
    (hγ : ∀ t ∈ Icc (-T) T, HasDerivWithinAt γ (γ' t) (Icc (-T) T) t)
    (hγ'c : ContinuousOn γ' (Icc (-T) T))
    (hγb : ∀ t ∈ Icc (-T) T, γ t ∈ Metric.closedBall (0 : 𝔼) R)
    (hB : ∀ t ∈ Icc (-T) T, ‖η' t‖ ≤ B ∧ ‖γ' t‖ ≤ B)
    (hlo : γ (-T) = η (-T)) (hhi : γ T = η T)
    (hγi : IntervalIntegrable (fun t => G (γ t) (γ' t) (γ' t)) volume (-T) T)
    (hDGi : IntervalIntegrable (fun t => DG (η t) (η' t) (η' t) (γ t - η t)) volume (-T) T)
    (hsmall : 4 * T ^ 2 * (36 * M ^ 2 * B ^ 2 / c₀ + 9 * M₂ * B ^ 2) ≤ c₀) :
    2 * T ≤ ∫ t in (-T)..T, G (γ t) (γ' t) (γ' t) := by
  have h := energy_comparison hgeo hsym hd hcη hf hf1 hco hM hM₂ hγ hγ'c hγb hB hlo hhi
    hγi hDGi hsmall
  have hT : -T ≤ T := by linarith [hgeo.hτ]
  have e : ∫ t in (-T)..T, G (η t) (η' t) (η' t) = ∫ t in (-T)..T, (1 : ℝ) :=
    integral_congr fun t ht => hgeo.unit t (by rwa [uIcc_of_le hT] at ht)
  rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  linarith

end MathlibExt.Analysis.Scattering.LensEnergyComparison3D
