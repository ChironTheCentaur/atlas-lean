/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SHGForward3D
public import MathlibExt.Analysis.Scattering.SHGMaxwellUnique3D

/-!
# Uniqueness of small solutions (rung R2, second half, of the SHG line)

Plan: `diffraction-tomography/shg/LEAN_PLAN.md` §4, rung R2; interface
`diffraction-tomography/shg/r23/INTERFACE.md` and R1's frozen signatures
`diffraction-tomography/shg/r1/SIGNATURES.lean` (module `SHGForward3D`).

* `linvG_RV_eq_coefK`: if `∇×∇×w − k²w = Σ_series(RV F)` on `Q` for a PEC field `w` of finite
  `W²,𝒫` norm, then the weighted coefficients of `w` are `L_k⁻¹ (RV F)` (the mode identity
  `pecCoeff_maxwell` and the explicit inverse `Linv`, at any gapped wave number).
* `phiS_coef_of_sol`: a small solution `(u₁,u₂)` gives a fixed point of R1's `PhiS`, with the
  ω channel at `k` (gap `1/8`) and the 2ω channel at `2k` (gap `1/2`).
* `eqOn_of_isSmallSolS_rep` and `exists_sUniq`: two small solutions agree on `Q̄`, by the
  contraction bound, so `SUniq` holds below an explicit radius.

R1's statements that are not yet theorems enter as hypotheses of their frozen `Prop` names
(`Fn2F1EqStmt`, `Fn2F2EqStmt`, `NormPhiSSubLeStmt`, `ExistsSFwdDataStmt`); once R1 proves them
the hypotheses are discharged by applying these theorems to R1's proofs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.SHGForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

/-! ### The inverse symbol at a gapped wave number -/

lemma gapG_ne (G : GapK) (n : Z3) : sqn n - G.k ^ 2 ≠ 0 := by
  intro h
  have := G.hgap n
  rw [h, abs_zero] at this
  linarith [G.hg0]

lemma Linv_mul_Lsym_CG (G : GapK) (n : Z3) (l p : Fin 3) :
    ∑ m, (Linv G.k n l m : ℂ) * (Lsym G.k n m p : ℂ) = if l = p then 1 else 0 := by
  have h := Lsym_mul_Linv_CG G n p l
  rw [show (if l = p then (1 : ℂ) else 0) = if p = l then 1 else 0 by
    by_cases hh : l = p
    · subst hh; rfl
    · simp only [hh, Ne.symm hh, ↓reduceIte]]
  rw [← h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Linv_symm G.k n l m, Lsym_symm G.k n m p, mul_comm]

/-- **Coefficients of a solution of `∇×∇×w − k²w = F`.** For a PEC field `w ∈ C²(Q̄)` of finite
`W²,𝒫` norm with `∇×∇×w − k²w` equal on `Q` to the series of `RV F`, at a gapped `k`, the
weighted coefficients of `w` are `L_k⁻¹ (RV F)`. -/
theorem linvG_RV_eq_coefK {G : GapK} {w : VF} (hw : ContDiffOn ℝ 2 w cubeQc)
    (hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w x j = 0)
    (hs : ∀ j, Summable fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖) {F : VC}
    (hG : ∀ x ∈ cubeQ, (curlW (curlW w) x - ((G.k ^ 2 : ℝ) : ℂ) • w x) = wfunK (RV F) x) :
    LinvG G (RV F) = coefK w hs := by
  set a := coefK w hs
  have hkey : ∀ l n, ∑ j, (Lsym G.k n l j : ℂ) * uw2 (a j) n = uw2 (RV F l) n := by
    intro l n
    have h1 := pecCoeff_maxwell hw hwt G.k l n
    rw [pecCoeff_congr hG, pecCoeff_wfunK (isPEC_RV _)] at h1
    simp only [symbol_eq_Lsym] at h1
    have h2 : ∀ j, pecCoeff w j n = -uw2 (a j) n := fun j => by rw [uw2_coefK, neg_neg]
    simp only [h2, mul_neg, Finset.sum_neg_distrib] at h1
    linear_combination h1
  ext1 l; ext n
  have hw2 : (wt2 n : ℂ) ≠ 0 := by exact_mod_cast (wt2_pos n).ne'
  have hb : uw2 (a l) n = ∑ m, (Linv G.k n l m : ℂ) * uw2 (RV F m) n := by
    simp only [← hkey, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, Linv_mul_Lsym_CG, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have ha : a l n = (wt2 n : ℂ) * uw2 (a l) n := by
    rw [uw2_apply]; field_simp
  rw [LinvG_apply, ha, hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [uw2_apply]
  field_simp

/-! ### A small solution is a fixed point of `PhiS` -/

lemma tAct_eq_zero_of_zero {χ : Tens} {x : R3} (h : ∀ i j l, χ i j l x = 0) (A B : Fin 3 → ℂ) :
    tAct χ x A B = 0 := by
  funext i
  simp [tAct, h]

/-- **A small solution gives a fixed point.** If `(u₁,u₂)` is a small solution for `(χ,χo)` with
datum `v` and the data `d` represent `χ`, `χo`, `v` (`SRep`), then the pair of weighted coefficient
families of `u₁ − v` and `u₂` is a fixed point of `PhiS d`. -/
theorem phiS_coef_of_sol (h1 : Fn2F1EqStmt) (h2 : Fn2F2EqStmt) {aK : ℝ} (haK : 0 < aK)
    {χ χo : Tens} {v : VF} {d : SFwdData} (hr : SRep aK χ χo v d) (hv : IsMaxData d.k v)
    {r₀ : ℝ} {u₁ u₂ : VF} (hu : IsSmallSolS χ χo d.k r₀ v u₁ u₂) :
    PhiS d (coefK (fun x => u₁ x - v x) hu.2.2.2.2.2.1.1, coefK u₂ hu.2.2.2.2.2.2.1) =
      (coefK (fun x => u₁ x - v x) hu.2.2.2.2.2.1.1, coefK u₂ hu.2.2.2.2.2.2.1) := by
  set w₁ : VF := fun x => u₁ x - v x with hw₁def
  set a₁ := coefK w₁ hu.2.2.2.2.2.1.1
  set a₂ := coefK u₂ hu.2.2.2.2.2.2.1
  have hvC : ContDiffOn ℝ 2 v cubeQc := (hv.1.of_le (by norm_num)).contDiffOn
  have hwC : ContDiffOn ℝ 2 w₁ cubeQc := hu.1.sub hvC
  have hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w₁ x j = 0 :=
    fun x hx i hi j hj => by simp [w₁, (hu.2.2.2.2.1 x hx i hi j hj).1]
  have hwt₂ : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u₂ x j = 0 :=
    fun x hx i hi j hj => (hu.2.2.2.2.1 x hx i hi j hj).2
  have hrep1 : ∀ x ∈ cubeQ, ∀ j, v x j + wfunK a₁ x j = u₁ x j := fun x hx j => by
    rw [wfunK_coefK hwC.continuousOn hwt hx]; simp [w₁]
  have hrep2 : ∀ x ∈ cubeQ, wfunK a₂ x = u₂ x := fun x hx =>
    wfunK_coefK hu.2.1.continuousOn hwt₂ hx
  have hF1 : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (F1 d a₁ a₂ l) x = 0 := fun l x hx hK => by
    rw [h1 hr a₁ a₂ l x hx, tAct_eq_zero_of_zero (fun i j l => hr.zero_o i j l x hK)]
    simp
  have hF2 : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (F2 d a₁ l) x = 0 := fun l x hx hK => by
    rw [h2 hr a₁ l x hx, tAct_eq_zero_of_zero (fun i j l => hr.zero i j l x hK)]
    rfl
  refine Prod.ext ?_ ?_
  · change LinvG (G1 d) (RV (F1 d a₁ a₂)) = a₁
    refine linvG_RV_eq_coefK hwC hwt _ fun x hx => ?_
    have e1 := curlW_curlW_sub hu.1 hvC (cubeQ_subset_cubeQc hx)
    rw [curlW_curlW_eq v hx, hv.2 x] at e1
    funext l
    have e3 : wfunK (RV (F1 d a₁ a₂)) x l =
        (2 : ℂ) * tAct χo x (fun j => conj (u₁ x j)) (u₂ x) l := by
      change fn2 (Rm l (F1 d a₁ a₂ l)) x = _
      rw [fn2_Rm_of_vanish haK l _ (hF1 l) hx, h1 hr a₁ a₂ l x (mem_boxB_of_mem_cubeQ hx),
        hrep2 x hx]
      simp only [hrep1 x hx]
    have e1l := congrFun e1 l
    have e2l := congrFun (hu.2.2.1 x hx) l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1l e2l ⊢
    rw [e3]
    change curlW (curlW w₁) x l - ((d.k ^ 2 : ℝ) : ℂ) * w₁ x l = _
    rw [e1l]
    simp only [w₁, Pi.sub_apply]
    linear_combination e2l
  · change LinvG (G2 d) (RV (F2 d a₁)) = a₂
    refine linvG_RV_eq_coefK hu.2.1 hwt₂ _ fun x hx => ?_
    funext l
    have e3 : wfunK (RV (F2 d a₁)) x l = tAct χ x (u₁ x) (u₁ x) l := by
      change fn2 (Rm l (F2 d a₁ l)) x = _
      rw [fn2_Rm_of_vanish haK l _ (hF2 l) hx, h2 hr a₁ l x (mem_boxB_of_mem_cubeQ hx)]
      have : v x + wfunK a₁ x = u₁ x := funext fun j => hrep1 x hx j
      rw [this]
    have e2l := congrFun (hu.2.2.2.1 x hx) l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e2l ⊢
    rw [e3]
    change curlW (curlW u₂) x l - (((2 * d.k) ^ 2 : ℝ) : ℂ) * u₂ x l = _
    have e4 : (2 * d.k) ^ 2 = 4 * d.k ^ 2 := by ring
    rw [e4]
    exact e2l

/-! ### Uniqueness -/

lemma U1_apply (d : SFwdData) (a₁ : VC) (j : Fin 3) : U1 d a₁ j = d.V j + cvw2 d.chi (a₁ j) := rfl

lemma U2_apply (d : SFwdData) (a₂ : VC) (j : Fin 3) : U2 d a₂ j = cvw2 d.chi (a₂ j) := rfl

lemma norm_U1_le_c {d : SFwdData} {cχ m : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m) (a₁ : VC) :
    ‖U1 d a₁‖ ≤ m + cχ * ‖a₁‖ := by
  rw [norm_VC]
  calc ∑ j, ‖U1 d a₁ j‖ ≤ ∑ j, (‖d.V j‖ + cχ * ‖a₁ j‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [U1_apply]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        exact (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right hχ (norm_nonneg _))
    _ = ‖d.V‖ + cχ * ‖a₁‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, norm_VC, norm_VC]
    _ ≤ m + cχ * ‖a₁‖ := by linarith

lemma norm_U2_le_c {d : SFwdData} {cχ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (a₂ : VC) :
    ‖U2 d a₂‖ ≤ cχ * ‖a₂‖ := by
  rw [norm_VC]
  calc ∑ j, ‖U2 d a₂ j‖ ≤ ∑ j, cχ * ‖a₂ j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [U2_apply]
        exact (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right hχ (norm_nonneg _))
    _ = cχ * ‖a₂‖ := by rw [← Finset.mul_sum, norm_VC]

/-- **Two small solutions with a common representation agree on `Q̄`**, in both channels, when
`cPhiS Λ c_χ (m + c_χ r₀) < 1`. -/
theorem eqOn_of_isSmallSolS_rep (h1 : Fn2F1EqStmt) (h2 : Fn2F2EqStmt) (hN : NormPhiSSubLeStmt)
    {aK : ℝ} (haK : 0 < aK) {χ χo : Tens} {v : VF} {d : SFwdData} (hr : SRep aK χ χo v d)
    (hv : IsMaxData d.k v) {cχ m Λ r₀ : ℝ} (ha : ∀ i j l, ‖d.a i j l‖ ≤ Λ)
    (hao : ∀ i j l, ‖d.ao i j l‖ ≤ Λ) (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m)
    (hsmall : cPhiS d * Λ * cχ * (m + cχ * r₀) < 1) {u₁ u₂ u₁' u₂' : VF}
    (hu : IsSmallSolS χ χo d.k r₀ v u₁ u₂) (hu' : IsSmallSolS χ χo d.k r₀ v u₁' u₂') :
    EqOn u₁ u₁' cubeQc ∧ EqOn u₂ u₂' cubeQc := by
  set p : VC × VC := (coefK (fun x => u₁ x - v x) hu.2.2.2.2.2.1.1, coefK u₂ hu.2.2.2.2.2.2.1)
  set q : VC × VC := (coefK (fun x => u₁' x - v x) hu'.2.2.2.2.2.1.1, coefK u₂' hu'.2.2.2.2.2.2.1)
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hV
  set s := m + cχ * r₀
  have hp1 : ‖U1 d p.1‖ ≤ s := (norm_U1_le_c hχ hV _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (norm_coefK_le hu.2.2.2.2.2.1) hc0) m)
  have hq1 : ‖U1 d q.1‖ ≤ s := (norm_U1_le_c hχ hV _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (norm_coefK_le hu'.2.2.2.2.2.1) hc0) m)
  have hp2 : ‖U2 d p.2‖ ≤ s := (norm_U2_le_c hχ _).trans
    ((mul_le_mul_of_nonneg_left (norm_coefK_le hu.2.2.2.2.2.2) hc0).trans
      (le_add_of_nonneg_left hm0))
  have hq2 : ‖U2 d q.2‖ ≤ s := (norm_U2_le_c hχ _).trans
    ((mul_le_mul_of_nonneg_left (norm_coefK_le hu'.2.2.2.2.2.2) hc0).trans
      (le_add_of_nonneg_left hm0))
  have hpq : p = q := by
    have h := hN d ha hao hχ p q hp1 hp2 hq1 hq2
    rw [phiS_coef_of_sol h1 h2 haK hr hv hu, phiS_coef_of_sol h1 h2 haK hr hv hu'] at h
    have h0 : ‖p - q‖ = 0 := by
      have := norm_nonneg (p - q)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hvC : ContDiffOn ℝ 2 v cubeQc := (hv.1.of_le (by norm_num)).contDiffOn
  have hwt : ∀ {u₁ u₂ : VF}, IsSmallSolS χ χo d.k r₀ v u₁ u₂ →
      ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → (fun x => u₁ x - v x) x j = 0 :=
    fun hu x hx i hi j hj => by simp [(hu.2.2.2.2.1 x hx i hi j hj).1]
  have hwt₂ : ∀ {u₁ u₂ : VF}, IsSmallSolS χ χo d.k r₀ v u₁ u₂ →
      ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u₂ x j = 0 :=
    fun hu x hx i hi j hj => (hu.2.2.2.2.1 x hx i hi j hj).2
  have hQ1 : EqOn u₁ u₁' cubeQ := fun x hx => by
    have e1 := wfunK_coefK ((hu.1.sub hvC).continuousOn) (hwt hu) (hs := hu.2.2.2.2.2.1.1) hx
    have e2 := wfunK_coefK ((hu'.1.sub hvC).continuousOn) (hwt hu') (hs := hu'.2.2.2.2.2.1.1) hx
    change wfunK p.1 x = _ at e1
    change wfunK q.1 x = _ at e2
    rw [hpq] at e1
    have := e1.symm.trans e2
    simpa using this
  have hQ2 : EqOn u₂ u₂' cubeQ := fun x hx => by
    have e1 := wfunK_coefK hu.2.1.continuousOn (hwt₂ hu) (hs := hu.2.2.2.2.2.2.1) hx
    have e2 := wfunK_coefK hu'.2.1.continuousOn (hwt₂ hu') (hs := hu'.2.2.2.2.2.2.1) hx
    change wfunK p.2 x = _ at e1
    change wfunK q.2 x = _ at e2
    rw [hpq] at e1
    exact e1.symm.trans e2
  refine ⟨hQ1.of_subset_closure hu.1.continuousOn hu'.1.continuousOn cubeQ_subset_cubeQc ?_,
    hQ2.of_subset_closure hu.2.1.continuousOn hu'.2.1.continuousOn cubeQ_subset_cubeQc ?_⟩ <;>
    rw [closure_cubeQ]

/-- The contraction constant as a function of `k` alone: `cPhiS d = cS d.k`. -/
def cS (k : ℝ) : ℝ := 96 * (ckG (1 / 8) k + ckG (1 / 2) (2 * k))

lemma cPhiS_eq (d : SFwdData) : cPhiS d = cS d.k := rfl

lemma cS_nonneg (k : ℝ) : 0 ≤ cS k := by unfold cS ckG; positivity

/-- The uniqueness radius `1 / (2 (C_d + C_χ + 1) (c_S Λ C_χ + 1))`, `Λ = 16 C_W |M|`. -/
def uniqRadS (k M Cd cχ : ℝ) : ℝ := 1 / (2 * (Cd + cχ + 1) * (cS k * (16 * CW * |M|) * cχ + 1))

lemma uniqRadS_pos {k M Cd cχ : ℝ} (hCd : 0 ≤ Cd) (hχ : 0 ≤ cχ) : 0 < uniqRadS k M Cd cχ := by
  have := CW_nonneg; have := cS_nonneg k
  unfold uniqRadS; positivity

lemma small_of_le_uniqRadS {k M Cd cχ ρ₀ r₀ m : ℝ} (hCd : 0 ≤ Cd) (hχ : 0 ≤ cχ)
    (hr : 0 ≤ r₀) (hρ₁ : ρ₀ ≤ uniqRadS k M Cd cχ) (hr₁ : r₀ ≤ uniqRadS k M Cd cχ)
    (hm : m ≤ Cd * ρ₀) : cS k * (16 * CW * |M|) * cχ * (m + cχ * r₀) < 1 := by
  have := CW_nonneg; have := cS_nonneg k
  set L := cS k * (16 * CW * |M|) * cχ with hL
  have hL0 : 0 ≤ L := by positivity
  set T := Cd + cχ + 1 with hT'
  have hT : 0 < T := by positivity
  set R := uniqRadS k M Cd cχ with hR'
  have hR : R * (2 * T * (L + 1)) = 1 := by
    rw [hR', uniqRadS, ← hT', ← hL]; field_simp
  have hs : m + cχ * r₀ ≤ T * R := by
    have h1 : Cd * ρ₀ ≤ Cd * R := mul_le_mul_of_nonneg_left hρ₁ hCd
    have h2 : cχ * r₀ ≤ cχ * R := mul_le_mul_of_nonneg_left hr₁ hχ
    have hR0 : 0 ≤ R := (uniqRadS_pos hCd hχ).le
    have : T * R = Cd * R + cχ * R + R := by rw [hT']; ring
    linarith
  have hTR : T * R * (2 * (L + 1)) = 1 := by linarith
  have h3 : L * (m + cχ * r₀) ≤ L * (T * R) := mul_le_mul_of_nonneg_left hs hL0
  have h4 : L * (T * R) * (2 * (L + 1)) = L := by rw [mul_assoc, hTR, mul_one]
  have h5 : L * (T * R) < 1 := by
    have hpos : 0 < 2 * (L + 1) := by positivity
    by_contra hc
    push Not at hc
    have : 1 * (2 * (L + 1)) ≤ L * (T * R) * (2 * (L + 1)) := by gcongr
    linarith
  linarith

/-- **Uniqueness of small solutions** (R2). For `0 < a < π/2`, `M`, `k > 0` with `8k²` odd there is
`r₁ > 0` with `SUniq a M k r₁`. R1's statements enter as hypotheses of their frozen names. -/
theorem exists_sUniq (h1 : Fn2F1EqStmt) (h2 : Fn2F2EqStmt) (hN : NormPhiSSubLeStmt)
    (hEx : ExistsSFwdDataStmt) {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ SUniq a M k r₁ := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  refine ⟨uniqRadS k M Cd (chiSizeK a), uniqRadS_pos hCd0 hχ0,
    fun ρ₀ r₀ _hρ hr hρ₁ hr₁ χ χo hχ hχo v hv hvρ u₁ u₂ u₁' u₂' hu hu' => ?_⟩
  obtain ⟨d, rfl, hrep, hχn, hV, hA, hAo⟩ := hEx ha ha2 hχ hχo hk hk8 hv.1
  exact eqOn_of_isSmallSolS_rep h1 h2 hN ha hrep hv hA hAo hχn hV
    (by rw [cPhiS_eq]; exact small_of_le_uniqRadS hCd0 hχ0 hr hρ₁ hr₁ (hCd v ρ₀ hv.1 hvρ))
    hu hu'

/-- **R3's input from R1 and R2.** With R1's four statements and R1's existence with sizes,
`SSharpSize` holds below a radius `r₂ ≤ 1`, so `lemmaES` and `lemmaPS` apply. -/
theorem exists_sSharpSize (h1 : Fn2F1EqStmt) (h2 : Fn2F2EqStmt) (hN : NormPhiSSubLeStmt)
    (hEx : ExistsSFwdDataStmt) {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1)
    (hE : ∃ r C, 0 < r ∧ 0 ≤ C ∧ SExistSize a M k r C) :
    ∃ r₂ C₃ : ℝ, 0 < r₂ ∧ r₂ ≤ 1 ∧ 0 ≤ C₃ ∧ SSharpSize a M k r₂ C₃ :=
  sSharpSize_of_exists (exists_sUniq h1 h2 hN hEx ha ha2 M hk hk8) hE

/-! ### R2 on R1, unconditional -/

/-- **Uniqueness of small solutions**, with R1's four interface results discharged. -/
theorem exists_sUniq_uncond {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ SUniq a M k r₁ :=
  exists_sUniq fn2_F1_eq fn2_F2_eq norm_PhiS_sub_le exists_sFwdData ha ha2 M hk hk8

/-- **R3's sharp-size input**, unconditional: R1's existence with sizes plus R2's uniqueness. -/
theorem exists_sSharpSize_uncond {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) :
    ∃ r₂ C₃ : ℝ, 0 < r₂ ∧ r₂ ≤ 1 ∧ 0 ≤ C₃ ∧ SSharpSize a M k r₂ C₃ :=
  exists_sSharpSize fn2_F1_eq fn2_F2_eq norm_PhiS_sub_le exists_sFwdData ha ha2 M hk hk8
    (exists_sExistSize ha ha2 M hk hk8)

end MathlibExt.Analysis.Scattering.SHGForward3D
