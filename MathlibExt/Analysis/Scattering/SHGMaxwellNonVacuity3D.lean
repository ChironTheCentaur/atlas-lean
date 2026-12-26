/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SHGForward3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellNonVacuity3D

/-!
# Non-vacuity of the second-harmonic data hypothesis with `χ ≠ χ′` (rung R6)

The hypothesis `SDataClose k ρ₀ r₀ δ χ χo χ′ χo′` of the frozen Theorem S (`SHGStabThmS`) is met
by tensors in `SClass a M` with **`χ ≠ χ′`**, for **every** data size `ρ₀ > 0`, solution size
`r₀ > 0` and `δ > 0` (`shgNonVacuousS`). This is the strong form asked for in the R0 review
(`shg/r0/REVIEW_R0.md` §3): unlike Kerr there is no `r₀ < ρ₀²` corner, so no radius has to be
chosen small.

The pair is `χo = χo′ = χ = 0` and `χ′ = tφ` with `φ ≠ 0` in `SClass a M`, `t ∈ (0, 1]` small.
* For `(0, 0)` the datum is the small solution: `u₁ = v`, `u₂ = 0` (`isSmallSolS_zero`).
* For `(tφ, 0)`, R1's contraction (`exists_fixedPoint_PhiS`) runs with coefficient bound
  `Λ = t · 16 C_W |M|`, so its 2ω correction `u₂′ = wfunK p₂` has `‖p₂‖ ≤ r₂ = O(t)` and its ω
  correction `‖p₁‖ ≤ r₁ = O(t²)`; both fit under any `r₀` once `t` is small
  (`exists_isSmallSolS_wfunK_of_rep`, which is R1's `exists_isSmallSolS_of_rep` with the
  correction named).
* Kerr R6's trace bound `tanCurlSq_neg_wfunK_le` gives `‖ν×∇×u₂′‖² ≤ 48π² ‖p₂‖² ≤ δ²`.

The Kerr and R0/R1 files are imported, never edited.
-/

@[expose] public section

noncomputable section

open Set Real
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.SHGForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

/-- As `exists_isSmallSolS_of_rep`, with the corrections named and the radius `r₀` free:
`u₁ = v + wfunK p₁`, `u₂ = wfunK p₂` with `‖p₂‖ ≤ r₂`, whenever `r₁, r₂ ≤ r₀`. -/
theorem exists_isSmallSolS_wfunK_of_rep {aK : ℝ} (haK : 0 < aK) {χ χo : Tens} {v : VF}
    {d : SFwdData} (hr : SRep aK χ χo v d) (hv : IsMaxData d.k v) {cχ m Λ r₀ : ℝ}
    (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m)
    (ha : ∀ i j l, ‖d.a i j l‖ ≤ Λ) (hao : ∀ i j l, ‖d.ao i j l‖ ≤ Λ)
    (hsmall : cPhiS d * Λ * cχ * m ≤ 1 / 4) (h1 : r1S d Λ cχ m ≤ r₀) (h2 : r2S d Λ m ≤ r₀) :
    ∃ p : VC × VC, ‖p.2‖ ≤ r2S d Λ m ∧
      IsSmallSolS χ χo d.k r₀ v (v + wfunK p.1) (wfunK p.2) := by
  obtain ⟨p, hp1, hp2, hfix⟩ := exists_fixedPoint_PhiS d hχ hV ha hao hsmall
  have hfix1 : p.1 = LinvG (G1 d) (RV (F1 d p.1 p.2)) := by
    conv_lhs => rw [← hfix]
    rfl
  have hfix2 : p.2 = LinvG (G2 d) (RV (F2 d p.1)) := by
    conv_lhs => rw [← hfix]
    rfl
  have hpec1 : IsPEC p.1 := hfix1 ▸ isPEC_LinvG _ (isPEC_RV _)
  have hpec2 : IsPEC p.2 := hfix2 ▸ isPEC_LinvG _ (isPEC_RV _)
  have hF1 : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (F1 d p.1 p.2 l) x = 0 := fun l x hx hK => by
    rw [fn2_F1_eq hr p.1 p.2 l x hx, tAct_eq_zero_of (fun i j l => hr.zero_o i j l x hK)]
    simp
  have hF2 : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (F2 d p.1 l) x = 0 := fun l x hx hK => by
    rw [fn2_F2_eq hr p.1 l x hx, tAct_eq_zero_of (fun i j l => hr.zero i j l x hK)]
    rfl
  have e1 : (fun x => (v + wfunK p.1) x - v x) = wfunK p.1 := by funext x; simp
  refine ⟨p, hp2, ((hv.1.of_le (by norm_num)).add (contDiff_wfunK _)).contDiffOn,
    (contDiff_wfunK _).contDiffOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [curlW_curlW_eq _ hz, curlG_curlG_add (hv.1.of_le (by norm_num)) (contDiff_wfunK _)]
    funext l
    have h1 := congrFun (hv.2 z) l
    have h2 := curl_of_LinvG (G1 d) hfix1 haK l (hF1 l) hz
    rw [fn2_F1_eq hr p.1 p.2 l z (mem_boxB_of_mem_cubeQ hz)] at h2
    change curlG (curlG (wfunK p.1)) z l - ((d.k ^ 2 : ℝ) : ℂ) * wfunK p.1 z l = _ at h2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 + h2
  · intro z hz
    rw [curlW_curlW_eq _ hz]
    funext l
    have h2 := curl_of_LinvG (G2 d) hfix2 haK l (hF2 l) hz
    rw [fn2_F2_eq hr p.1 l z (mem_boxB_of_mem_cubeQ hz)] at h2
    change curlG (curlG (wfunK p.2)) z l - (((2 * d.k) ^ 2 : ℝ) : ℂ) * wfunK p.2 z l = _ at h2
    have e : (((2 * d.k) ^ 2 : ℝ) : ℂ) = ((4 * d.k ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e] at h2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [h2]; rfl
  · intro x _ i hi j hij
    refine ⟨?_, wfunK_eq_zero_of_face hpec2 hij hi⟩
    simp [wfunK_eq_zero_of_face hpec1 hij hi]
  · rw [e1]; exact w2PNormLe_mono (w2PNormLe_wfunK hpec1) (hp1.trans h1)
  · exact w2PNormLe_mono (w2PNormLe_wfunK hpec2) (hp2.trans h2)

/-- `tφ ∈ SClass a (|t| M)` for `φ ∈ SClass a M`. -/
theorem sClass_const_mul {a M : ℝ} {φ : Tens} (hφ : SClass a M φ) (t : ℝ) :
    SClass a (|t| * M) (fun i j l x => t * φ i j l x) :=
  ⟨fun i j l => kClass_const_mul (hφ.1 i j l) t, fun i j l x => by simp only [hφ.2 i j l x]⟩

lemma sClass_mono {a M M' : ℝ} {χ : Tens} (h : SClass a M χ) (h0 : 0 ≤ M) (hle : M ≤ M') :
    SClass a M' χ :=
  ⟨fun i j l => kClass_mono (h.1 i j l) h0 hle, h.2⟩

/-- **Non-vacuity of Theorem S's hypothesis with `χ ≠ χ′`, strong form** (R0 review §3): for
every data size `ρ₀ > 0`, solution size `r₀ > 0` and `δ > 0` there are tensors in `SClass a M`
with `χ ≠ χ′` whose 2ω tangential-curl data are `δ`-close. -/
def SHGNonVacuousS : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
    (∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) →
    ∀ ρ₀ r₀ δ : ℝ, 0 < ρ₀ → 0 < r₀ → 0 < δ →
      ∃ χ χo χ' χo' : Tens, SClass a M χ ∧ SClass a M χo ∧ SClass a M χ' ∧ SClass a M χo' ∧
        χ ≠ χ' ∧ SDataClose k ρ₀ r₀ δ χ χo χ' χo'

theorem shgNonVacuousS : SHGNonVacuousS := by
  intro a ha ha2 M hM k hk hk8 ρ₀ r₀ δ hρ₀ hr₀ hδ
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  obtain ⟨φ, hφ, hφ0⟩ := exists_sClass_ne_zero a M ha ha2 hM
  have hCW := CW_nonneg
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  have c1 := ckG_pos (g := 1 / 8) (by norm_num) k
  have c2 := ckG_pos (g := 1 / 2) (by norm_num) (2 * k)
  have hπ := Real.pi_pos
  set Λ₀ := 16 * CW * |M| with hΛ₀
  have hΛ0 : 0 ≤ Λ₀ := by positivity
  set m₀ := Cd * ρ₀ with hm₀
  have hm00 : 0 ≤ m₀ := by positivity
  set P := cPhiK k * Λ₀ * chiSizeK a * m₀ with hP
  have hP0 : 0 ≤ P := by unfold cPhiK at hP; rw [hP]; positivity
  set A := 96 * ckG (1 / 2) (2 * k) * Λ₀ * m₀ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set B := 96 * ckG (1 / 8) k * Λ₀ * chiSizeK a * m₀ * A with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨t, htd⟩ : ∃ t, t = min 1 (min (1 / (4 * (P + 1)))
      (min (r₀ / (A + B + 1)) (δ / (7 * π * (A + 1))))) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htd]; positivity
  have ht1 : t ≤ 1 := htd ▸ min_le_left _ _
  have ht2 : t ≤ 1 / (4 * (P + 1)) := htd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : t ≤ r₀ / (A + B + 1) :=
    htd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : t ≤ δ / (7 * π * (A + 1)) :=
    htd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the three consequences of the choice of `t`
  have htP : t * P ≤ 1 / 4 := by
    calc t * P ≤ 1 / (4 * (P + 1)) * P := by gcongr
      _ = 1 / 4 * (P / (P + 1)) := by field_simp
      _ ≤ 1 / 4 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = 1 / 4 := mul_one _
  have htAB : t * (A + B) ≤ r₀ := by
    calc t * (A + B) ≤ r₀ / (A + B + 1) * (A + B) := by gcongr
      _ = r₀ * ((A + B) / (A + B + 1)) := by field_simp
      _ ≤ r₀ * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = r₀ := mul_one _
  have htA : t * A ≤ δ / (7 * π) := by
    calc t * A ≤ δ / (7 * π * (A + 1)) * A := by gcongr
      _ = δ / (7 * π) * (A / (A + 1)) := by field_simp
      _ ≤ δ / (7 * π) * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = δ / (7 * π) := mul_one _
  have hφt : SClass a (|t| * M) (fun i j l x => t * φ i j l x) := sClass_const_mul hφ t
  have htM : |t| * M ≤ M := by rw [abs_of_pos ht0]; nlinarith
  refine ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun i j l x => t * φ i j l x, fun _ _ _ _ => 0,
    sClass_zero a M, sClass_zero a M, sClass_mono hφt (by positivity) htM, sClass_zero a M,
    ?_, ?_⟩
  · intro h
    apply hφ0
    funext i j l x
    have hx := congrFun (congrFun (congrFun (congrFun h i) j) l) x
    have : t * φ i j l x = 0 := hx.symm
    simpa [ht0.ne'] using this
  · intro v hv hvρ
    obtain ⟨d, rfl, hr, hχ, hV, han, haon⟩ :=
      exists_sFwdData ha ha2 hφt (sClass_zero a (|t| * M)) hk hk8 hv.1
    have hm := hCd v ρ₀ hv.1 hvρ
    have hm0 : 0 ≤ dataSizeK a v :=
      Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
    have hΛ : 16 * CW * |(|t| * M)| = t * Λ₀ := by
      rw [abs_mul, abs_abs, abs_of_pos ht0, hΛ₀]; ring
    rw [hΛ] at han haon
    have hsmall : cPhiS d * (t * Λ₀) * chiSizeK a * dataSizeK a v ≤ 1 / 4 := by
      calc cPhiS d * (t * Λ₀) * chiSizeK a * dataSizeK a v
          ≤ cPhiS d * (t * Λ₀) * chiSizeK a * m₀ := by
            have : 0 ≤ cPhiS d := by unfold cPhiS; positivity
            gcongr
        _ = t * P := by rw [hP]; unfold cPhiS cPhiK; ring
        _ ≤ 1 / 4 := htP
    have hr2 : r2S d (t * Λ₀) (dataSizeK a v) ≤ t * A := by
      rw [r2S, hA]
      calc 96 * ckG (1 / 2) (2 * d.k) * (t * Λ₀) * dataSizeK a v ^ 2
          ≤ 96 * ckG (1 / 2) (2 * d.k) * (t * Λ₀) * m₀ ^ 2 := by gcongr
        _ = t * (96 * ckG (1 / 2) (2 * d.k) * Λ₀ * m₀ ^ 2) := by ring
    have hr20 : 0 ≤ r2S d (t * Λ₀) (dataSizeK a v) := by rw [r2S]; positivity
    have hr1 : r1S d (t * Λ₀) (chiSizeK a) (dataSizeK a v) ≤ t * B := by
      rw [r1S]
      calc 96 * ckG (1 / 8) d.k * (t * Λ₀) * chiSizeK a * dataSizeK a v *
            r2S d (t * Λ₀) (dataSizeK a v)
          ≤ 96 * ckG (1 / 8) d.k * (t * Λ₀) * chiSizeK a * m₀ * (t * A) := by gcongr
        _ = t * (t * (96 * ckG (1 / 8) d.k * Λ₀ * chiSizeK a * m₀ * A)) := by ring
        _ ≤ t * (1 * B) := by
            gcongr
        _ = t * B := by ring
    have hrr1 : r1S d (t * Λ₀) (chiSizeK a) (dataSizeK a v) ≤ r₀ :=
      hr1.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA0) ht0.le).trans htAB)
    have hrr2 : r2S d (t * Λ₀) (dataSizeK a v) ≤ r₀ := 
      hr2.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB0) ht0.le).trans htAB)
    obtain ⟨p, hp2, hsol⟩ := exists_isSmallSolS_wfunK_of_rep ha hr hv hχ hV han haon hsmall
      hrr1 hrr2
    refine ⟨v, fun _ => 0, v + wfunK p.1, wfunK p.2, isSmallSolS_zero hr₀.le hv, hsol, ?_⟩
    have e : (fun x => (fun _ => (0 : Fin 3 → ℂ)) x - wfunK p.2 x) =
        fun y l => -wfunK p.2 y l := by
      funext x l
      simp
    rw [e]
    refine (tanCurlSq_neg_wfunK_le p.2).trans ?_
    have hw' : ‖p.2‖ ≤ δ / (7 * π) := hp2.trans (hr2.trans htA)
    have hwn : 0 ≤ ‖p.2‖ := norm_nonneg _
    have h7 : 7 * π * ‖p.2‖ ≤ δ := by
      have := mul_le_mul_of_nonneg_left hw' (by positivity : (0 : ℝ) ≤ 7 * π)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith [mul_nonneg hπ.le hwn]

end MathlibExt.Analysis.Scattering.SHGForward3D
