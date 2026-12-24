/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepMiddle

/-!
# The separation and support geometry of `sepBlockIdentity_of_sep`

The outer tests are translates `Gm a i y = G0m i (y - blockShift P h a)` (same for `Gp`), the
middle tests lie in the slab `h ≤ L ≤ 3h` (Qiu: `h < L < 3h`), and `χ` is supported in
`[-cχ, cχ]²`. This file reduces `hsre`/`hsim`, `hcm`/`hcp`, `hBm`/`hBp`, `hGm`/`hGp` to
properties of the untranslated profiles `G0m`, `G0p`:

* `le_dist_of_L_gap`: a gap `Kδ` in a linear coordinate with `|L v| ≤ K ‖v‖` forces sup distance
  `≥ δ`; `abs_chartL_le` (`K = 2` for every chart mirror), `abs_coordQiuFrame_L_le`;
* `sepProdTest_append`, `sepProdTest_translate`: separated test lists glue and translate;
* `L_blockShift`, `L_translate_bounds`: the shift moves `L` by `h (2 + a₁) ∈ [h(2-cχ), h(2+cχ)]`;
* **`sepProdTest_offsetTests`**: `hsre` (and `hsim`) for every `A', A''` in the `χ` box, from
  `SepProdTest δ G0m`, `SepProdTest δ G0p`, the middle in the slab, and the two **gap
  conditions** `L y + h(2 + cχ) + Kδ ≤ h` on `supp G0m`, `3h + Kδ ≤ L y + h(2 - cχ)` on `supp G0p`;
* `supportedIn_translate`, `supportedIn_blockShift` (`hcm`, `hcp`), `abs_translate_le` (`hBm`,
  `hBp`), `continuous_translate` (`hGm`, `hGp`).

The gap conditions are what the strip vectors (`IsOffsetTranslate`) must supply about their
profiles' supports; they are stated, not proved, here.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.SepDensity

variable {d : ℕ}

/-! ## Distance from a gap in a linear coordinate -/

theorem le_dist_of_L_gap (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) {K δ a b : ℝ} (hK : 0 < K)
    (hL : ∀ v, |L v| ≤ K * ‖v‖) {y y' : Fin d → ℝ} (hy : L y ≤ a) (hy' : b ≤ L y')
    (hab : a + K * δ ≤ b) : δ ≤ dist y y' := by
  have h := hL (y' - y)
  rw [map_sub] at h
  have h1 : K * δ ≤ K * dist y y' := by
    rw [dist_comm, dist_eq_norm]
    have := le_abs_self (L y' - L y)
    linarith
  exact le_of_mul_le_mul_left h1 hK

/-- Every chart height is `2`-Lipschitz in the sup norm. -/
theorem abs_chartL_le (c : ChartMirror d) (v : Fin d → ℝ) : |chartL c v| ≤ 2 * ‖v‖ := by
  have hk : ∀ k, |v k| ≤ ‖v‖ := fun k => by
    have := norm_le_pi_norm v k; rwa [Real.norm_eq_abs] at this
  cases c with
  | coord i =>
    change |v i| ≤ 2 * ‖v‖
    linarith [hk i, norm_nonneg v]
  | diag i j hij =>
    change |v i - v j| ≤ 2 * ‖v‖
    linarith [abs_sub (v i) (v j), hk i, hk j]

/-! ## Gluing and translating separated test lists -/

theorem sepProdTest_append {k₁ k₂ : ℕ} {δ : ℝ} {s : Fin k₁ → (Fin d → ℝ) → ℝ}
    {t : Fin k₂ → (Fin d → ℝ) → ℝ} (hs : SepProdTest δ s) (ht : SepProdTest δ t)
    (hst : ∀ i j y y', s i y ≠ 0 → t j y' ≠ 0 → δ ≤ dist y y') :
    SepProdTest δ (Fin.append s t) := by
  refine ⟨fun i => ?_, fun i i' hii y y' hy hy' => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hs.1 i
    | right j => simpa using ht.1 j
  · induction i using Fin.addCases with
    | left i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left] at hy hy'
        exact hs.2 i i' (fun h => hii (by rw [h])) y y' hy hy'
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at hy hy'
        exact hst i j y y' hy hy'
    | right j =>
      induction i' using Fin.addCases with
      | left i =>
        simp only [Fin.append_left, Fin.append_right] at hy hy'
        rw [dist_comm]; exact hst i j y' y hy' hy
      | right j' =>
        simp only [Fin.append_right] at hy hy'
        exact ht.2 j j' (fun h => hii (by rw [h])) y y' hy hy'

theorem sepProdTest_translate {k : ℕ} {δ : ℝ} {t : Fin k → (Fin d → ℝ) → ℝ}
    (ht : SepProdTest δ t) (s : Fin d → ℝ) : SepProdTest δ fun i y => t i (y - s) := by
  refine ⟨fun i => (ht.1 i).comp (continuous_id.sub continuous_const), ?_⟩
  intro i i' hii y y' hy hy'
  have := ht.2 i i' hii _ _ hy hy'
  rwa [dist_sub_right] at this

/-! ## The shift -/

theorem L_blockShift (P : PlanarFrame d) (h : ℝ) (a : ℝ × ℝ) :
    P.L (blockShift P h a) = h * (2 + a.1) := by
  simp [blockShift, P.L_e, P.L_u]

theorem L_translate_bounds (P : PlanarFrame d) {h cχ : ℝ} (hh : 0 ≤ h) {a : ℝ × ℝ}
    (ha : |a.1| ≤ cχ) : h * (2 - cχ) ≤ P.L (blockShift P h a) ∧
      P.L (blockShift P h a) ≤ h * (2 + cχ) := by
  rw [L_blockShift]
  have := abs_le.1 ha
  constructor <;> nlinarith

/-- **`hsre`/`hsim` of `sepBlockIdentity_of_sep`** from the two gap conditions on the
untranslated profiles. -/
theorem sepProdTest_offsetTests (P : PlanarFrame d) {K δ h cχ : ℝ} (hK : 0 < K)
    (hLK : ∀ v, |P.L v| ≤ K * ‖v‖) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    {k₁ k₂ k₃ : ℕ} {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₃ → (Fin d → ℝ) → ℝ}
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    (hGm0 : ∀ a i y, Gm a i y = G0m i (y - blockShift P h a))
    (hGp0 : ∀ a i y, Gp a i y = G0p i (y - blockShift P h a))
    {Gb : Fin k₂ → (Fin d → ℝ) → ℝ}
    (hm : SepProdTest δ G0m) (hp : SepProdTest δ G0p) (hb : SepProdTest δ Gb)
    (hbL : ∀ j y, Gb j y ≠ 0 → h ≤ P.L y ∧ P.L y ≤ 3 * h)
    (hmL : ∀ i y, G0m i y ≠ 0 → P.L y + h * (2 + cχ) + K * δ ≤ h)
    (hpL : ∀ i y, G0p i y ≠ 0 → 3 * h + K * δ ≤ P.L y + h * (2 - cχ))
    {A' A'' : ℝ × ℝ} (hA' : |A'.1| ≤ cχ) (hA'' : |A''.1| ≤ cχ) :
    SepProdTest δ (offsetTests Gm Gb Gp A' A'') := by
  have hGm : Gm A' = fun i y => G0m i (y - blockShift P h A') := by
    funext i y; exact hGm0 A' i y
  have hGp : Gp A'' = fun i y => G0p i (y - blockShift P h A'') := by
    funext i y; exact hGp0 A'' i y
  obtain ⟨_, hs'⟩ := L_translate_bounds P hh hA'
  obtain ⟨hs'', _⟩ := L_translate_bounds P hh hA''
  -- left test points: `L ≤ h - Kδ`; right test points: `L ≥ 3h + Kδ`
  have hmy : ∀ i y, Gm A' i y ≠ 0 → P.L y + K * δ ≤ h := by
    intro i y hy
    rw [hGm0] at hy
    have := hmL i _ hy
    rw [map_sub] at this
    linarith
  have hpy : ∀ i y, Gp A'' i y ≠ 0 → 3 * h + K * δ ≤ P.L y := by
    intro i y hy
    rw [hGp0] at hy
    have := hpL i _ hy
    rw [map_sub] at this
    linarith
  refine sepProdTest_append (by rw [hGm]; exact sepProdTest_translate hm _)
    (sepProdTest_append hb (by rw [hGp]; exact sepProdTest_translate hp _) ?_) ?_
  · intro j i y y' hy hy'
    exact le_dist_of_L_gap P.L hK hLK (hbL j y hy).2 (hpy i y' hy')
      (by linarith)
  · intro i j y y' hy hy'
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left] at hy'
      exact le_dist_of_L_gap P.L hK hLK (le_refl _) (hbL j y' hy').1
        (by linarith [hmy i y hy])
    | right j =>
      simp only [Fin.append_right] at hy'
      exact le_dist_of_L_gap P.L hK hLK (le_refl _) (hpy j y' hy')
        (by linarith [hmy i y hy, mul_nonneg hK.le hδ])

/-! ## Supports, bounds and continuity of the translates -/

theorem supportedIn_translate {R₀ r : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : SupportedIn R₀ g)
    {s : Fin d → ℝ} (hs : ‖s‖ ≤ r) : SupportedIn (R₀ + r) fun y => g (y - s) := by
  intro y hy k
  have h1 := hg _ hy k
  have h2 : |s k| ≤ r := by
    have := norm_le_pi_norm s k; rw [Real.norm_eq_abs] at this; linarith
  rw [Pi.sub_apply] at h1
  have := abs_sub_abs_le_abs_sub (y k) (s k)
  linarith

theorem norm_blockShift_le (P : PlanarFrame d) {h cχ : ℝ} (hh : 0 ≤ h) {a : ℝ × ℝ}
    (h1 : |a.1| ≤ cχ) (h2 : |a.2| ≤ cχ) :
    ‖blockShift P h a‖ ≤ h * ((2 + cχ) * ‖P.e‖ + cχ * ‖P.u‖) := by
  unfold blockShift
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  refine mul_le_mul_of_nonneg_left ?_ hh
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have ha1 : |2 + a.1| ≤ 2 + cχ := by
    have := abs_add_le 2 a.1; rw [abs_two] at this; linarith
  gcongr

/-- **`hcm`/`hcp` of `sepBlockIdentity_of_sep`** for the translates. -/
theorem supportedIn_blockShift (P : PlanarFrame d) {h cχ R₀ : ℝ} (hh : 0 ≤ h)
    {g : (Fin d → ℝ) → ℝ} (hg : SupportedIn R₀ g) {a : ℝ × ℝ} (h1 : |a.1| ≤ cχ)
    (h2 : |a.2| ≤ cχ) :
    SupportedIn (R₀ + h * ((2 + cχ) * ‖P.e‖ + cχ * ‖P.u‖)) fun y => g (y - blockShift P h a) :=
  supportedIn_translate hg (norm_blockShift_le P hh h1 h2)

/-- **`hBm`/`hBp`**: a translate keeps the sup bound. -/
theorem abs_translate_le {B : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : ∀ y, |g y| ≤ B) (s y : Fin d → ℝ) :
    |g (y - s)| ≤ B := hg _

/-- **`hGm`/`hGp`**: the translates are jointly continuous in (offset, point). -/
theorem continuous_translate (P : PlanarFrame d) (h : ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) :
    Continuous fun p : (ℝ × ℝ) × (Fin d → ℝ) => g (p.2 - blockShift P h p.1) := by
  refine hg.comp (continuous_snd.sub ?_)
  unfold blockShift
  fun_prop

/-- On the concrete `χ` (`cχ`), every offset with `χ A ≠ 0` lies in the box `|A₁|, |A₂| ≤ 5/4`. -/
theorem abs_le_of_cχ_ne {A : ℝ × ℝ} (hA : cχ A ≠ 0) : |A.1| ≤ 5 / 4 ∧ |A.2| ≤ 5 / 4 := by
  obtain ⟨h1, h2⟩ := cχ_supp hA
  exact ⟨h1.le, h2.le⟩

end StatMech.Ising.Scaling.Law.SepBlock
