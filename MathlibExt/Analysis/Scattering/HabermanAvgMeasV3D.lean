/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgMeas3D
public import MathlibExt.Analysis.Scattering.HabermanAvgPieceV3D

/-!
# Unbounded magnetic stability: `(τ, U)`-measurability of the frame constant of `V`

Piece `V`'s frame factor `YVt t τ (F.map (rotU U)) K J ε g0 g` is jointly measurable in `(τ, U)`
for measurable `K`, `J : ℝ → ℕ`. The slab multiplier is a measurable family over `ℝ × Rot`
(its modulus depends measurably on `τ`), and the number of amplitude bands `nBand` is a measurable
`ℕ`-valued function of `τ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceV3D
open MathlibExt.Analysis.Scattering.HabermanAvgMeas3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `avgOp` of a jointly measurable multiplier family is jointly strongly measurable (only the
measurability of the family is used). -/
theorem stronglyMeasurable_avgOp_of_meas {Ω : Type*} [MeasurableSpace Ω] {m : Ω → R3 → ℂ}
    (hm : Measurable (Function.uncurry m)) {f : R3 → ℂ} (hf : Integrable f) :
    StronglyMeasurable (fun p : Ω × R3 => avgOp m p.1 f p.2) := by
  simp only [avgOp, fourierInv_eq_phase]
  refine StronglyMeasurable.integral_prod_right'
    (f := fun q : (Ω × R3) × R3 => phase (inner ℝ q.2 q.1.2) * (m q.1.1 q.2 * 𝓕 f q.2)) ?_
  refine Measurable.stronglyMeasurable ?_
  refine (continuous_phase.measurable.comp ?_).mul ((hm.comp
    (measurable_fst.fst.prodMk measurable_snd)).mul
    ((HabermanAvgInterp3D.continuous_fourier_of_integrable hf).measurable.comp measurable_snd))
  exact Measurable.inner measurable_snd measurable_fst.snd

theorem measurable_eLpNorm_avgOp_of_meas {Ω : Type*} [MeasurableSpace Ω] {m : Ω → R3 → ℂ}
    (hm : Measurable (Function.uncurry m)) {f : R3 → ℂ} (hf : Integrable f) :
    Measurable fun ω : Ω => eLpNorm (avgOp m ω f) 3 volume := by
  have hS := stronglyMeasurable_avgOp_of_meas hm hf
  have hF := hS.measurable
  have h3 : Measurable fun ω : Ω => ∫⁻ x, ‖avgOp m ω f x‖ₑ ^ (3 : ℝ) :=
    (hF.eNorm.pow_const _).lintegral_prod_right'
  have e : (fun ω : Ω => eLpNorm (avgOp m ω f) 3 volume) = fun ω =>
      (∫⁻ x, ‖avgOp m ω f x‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
    funext ω
    exact eLpNorm_three_eq (hS.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [e]
  exact h3.pow_const _

/-- The slab family over `(τ, U)` with a `τ`-dependent modulus. -/
def slabTU (νf : ℝ → ℝ) (lam : ℝ) (F : HabFrame) (q : ℝ × Rot) : R3 → ℂ :=
  slabM (νf q.1) lam (e1S (F.map (rotU q.2)))

theorem measurable_slabTU {νf : ℝ → ℝ} (hν : Measurable νf) (lam : ℝ) (F : HabFrame) :
    Measurable (Function.uncurry (slabTU νf lam F)) := by
  have he : Measurable fun p : (ℝ × Rot) × R3 => ((e1S (F.map (rotU p.1.2)) : R3)) :=
    continuous_subtype_val.measurable.comp ((continuous_e1S_rot F).measurable.comp
      (measurable_snd.comp measurable_fst))
  have hi : Measurable fun p : (ℝ × Rot) × R3 =>
      inner ℝ ((e1S (F.map (rotU p.1.2)) : R3)) p.2 := Measurable.inner he measurable_snd
  have h1 : Measurable fun p : (ℝ × Rot) × R3 =>
      psi1 ((νf p.1.1)⁻¹ * inner ℝ ((e1S (F.map (rotU p.1.2)) : R3)) p.2) :=
    contDiff_psi1.continuous.measurable.comp
      (((hν.comp (measurable_fst.comp measurable_fst)).inv).mul hi)
  have h2 : Measurable fun p : (ℝ × Rot) × R3 => dBumpF (lam⁻¹ • p.2) :=
    contDiff_dBumpF.continuous.measurable.comp (continuous_snd.const_smul lam⁻¹).measurable
  exact h1.mul h2

theorem slabQ_eq_slabTU (F : HabFrame) (νf : ℝ → ℝ) (lam : ℝ) (g0 : R3 → ℂ)
    (g : Fin 3 → R3 → ℂ) (q : ℝ × Rot) :
    slabQ (F.map (rotU q.2)) (νf q.1) lam g0 g =
      eLpNorm (avgOp (slabTU νf lam F) q (fq0 lam g0)) 3 volume +
        ∑ i, eLpNorm (avgOp (slabTU νf lam F) q (fqi lam g i)) 3 volume := rfl

theorem measurable_slabQ_tau_rot {νf : ℝ → ℝ} (hν : Measurable νf) {lam : ℝ} (hlam : 0 < lam)
    (F : HabFrame) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => slabQ (F.map (rotU q.2)) (νf q.1) lam g0 g := by
  simp_rw [slabQ_eq_slabTU]
  exact (measurable_eLpNorm_avgOp_of_meas (measurable_slabTU hν lam F)
    (integrable_fq0 hlam hg0)).add (Finset.measurable_sum _ fun i _ =>
      measurable_eLpNorm_avgOp_of_meas (measurable_slabTU hν lam F) (integrable_fqi hlam hg i))

/-! ### `nBand` is measurable in its first argument -/

theorem nBand_le_iff (B lam : ℝ) (M : ℕ) :
    nBand B lam ≤ M ↔ (∃ n ≤ M, lam ≤ B * 2 ^ n) ∨ ¬ ∃ n : ℕ, lam ≤ B * 2 ^ n := by
  classical
  unfold nBand
  by_cases h : ∃ n : ℕ, lam ≤ B * 2 ^ n
  · simp only [h, ↓reduceDIte, not_true_eq_false, or_false]
    exact Nat.find_le_iff h M
  · simp only [h, ↓reduceDIte, zero_le, not_false_eq_true, or_true]

theorem measurableSet_nBand_le {B : ℝ → ℝ} (hB : Measurable B) (lam : ℝ) (M : ℕ) :
    MeasurableSet {τ : ℝ | nBand (B τ) lam ≤ M} := by
  simp_rw [nBand_le_iff]
  rw [Set.ofPred_or]
  refine MeasurableSet.union ?_ ?_
  · have e : {τ : ℝ | ∃ n ≤ M, lam ≤ B τ * 2 ^ n} = ⋃ n ∈ Finset.range (M + 1),
        {τ : ℝ | lam ≤ B τ * 2 ^ n} := by
      ext τ; simp
    rw [e]
    exact Finset.measurableSet_biUnion _ fun n _ =>
      measurableSet_le measurable_const (hB.mul_const _)
  · have e : {τ : ℝ | ¬ ∃ n : ℕ, lam ≤ B τ * 2 ^ n} = ⋂ n : ℕ, {τ : ℝ | ¬ lam ≤ B τ * 2 ^ n} := by
      ext τ; simp
    rw [e]
    exact MeasurableSet.iInter fun n => (measurableSet_le measurable_const (hB.mul_const _)).compl

theorem measurable_nBand {B : ℝ → ℝ} (hB : Measurable B) (lam : ℝ) :
    Measurable fun τ => nBand (B τ) lam := by
  refine measurable_to_countable' fun M => ?_
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · subst h0
    have e : (fun τ => nBand (B τ) lam) ⁻¹' {0} = {τ : ℝ | nBand (B τ) lam ≤ 0} := by
      ext τ; simp
    rw [e]; exact measurableSet_nBand_le hB lam 0
  · have e : (fun τ => nBand (B τ) lam) ⁻¹' {M} =
        {τ : ℝ | nBand (B τ) lam ≤ M} \ {τ : ℝ | nBand (B τ) lam ≤ M - 1} := by
      ext τ; simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq, not_le]; omega
    rw [e]
    exact (measurableSet_nBand_le hB lam M).diff (measurableSet_nBand_le hB lam (M - 1))

/-! ### The terms of `YV` -/

theorem measurable_of_nat1 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Φ : ℕ → α → β} (hΦ : ∀ n, Measurable (Φ n)) {N : α → ℕ} (hN : Measurable N) :
    Measurable fun a => Φ (N a) a := by
  have h : Measurable fun p : ℕ × α => Φ p.1 p.2 :=
    measurable_from_prod_countable_right fun n => hΦ n
  exact h.comp (hN.prodMk measurable_id)

theorem measurable_cutB_tau (ε : ℝ) (j : ℕ) (lam : ℝ) :
    Measurable fun τ : ℝ => cutB ε (habLev τ j) lam τ := by
  unfold cutB
  exact measurable_const.min ((((measurable_habLev j).pow_const _).mul
    (measurable_id.pow_const _)).mul measurable_const)

theorem measurable_Wv (a C : ℝ) (J j : ℕ) : Measurable fun τ : ℝ => Wv a C τ J j := by
  unfold Wv
  split_ifs
  · exact ((((measurable_habLev j).div measurable_id).pow_const _).const_mul _).pow_const _
  · exact (measurable_id.pow_const _).const_mul _

theorem measurable_vKJ_tau_rot (F : HabFrame) (J : ℕ) (ε a C : ℝ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) (k j : ℕ) :
    Measurable fun q : ℝ × Rot => vKJ q.1 (F.map (rotU q.2)) J ε a C g0 g k j := by
  have hB := measurable_cutB_tau ε j ((2 : ℝ) ^ k)
  have hW := measurable_Wv a C J j
  unfold vKJ
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    subst hk
    exact measurable_const.mul ((((measurable_cutB_tau ε j _).inv.mul hW).comp
      measurable_fst).ennreal_ofReal)
  · simp only [hk, ↓reduceIte]
    have hl : (0 : ℝ) < 2 ^ k := by positivity
    have hterm : ∀ n : ℕ, Measurable fun q : ℝ × Rot =>
        ∑ m ∈ Finset.range n,
          slabQ (F.map (rotU q.2))
            (nuS (habLev q.1 j) (cutB ε (habLev q.1 j) ((2 : ℝ) ^ k) q.1 * 2 ^ m)
            (bandHi (cutB ε (habLev q.1 j) ((2 : ℝ) ^ k) q.1) ((2 : ℝ) ^ k) m)) ((2 : ℝ) ^ k) g0 g *
          ENNReal.ofReal ((cutB ε (habLev q.1 j) ((2 : ℝ) ^ k) q.1 * 2 ^ m)⁻¹ *
            Wv a C q.1 J j) := by
      intro n
      refine Finset.measurable_sum _ fun m _ => ?_
      have hν : Measurable fun τ : ℝ => nuS (habLev τ j)
          (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ * 2 ^ m)
          (bandHi (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) m) := by
        unfold nuS bandHi
        exact ((measurable_habLev j).add (((hB.mul_const _).max
          ((hB.mul_const _).min measurable_const)).const_mul _)).div_const _
      exact (measurable_slabQ_tau_rot hν hl F hg0 hg).mul
        ((((hB.mul_const _).inv.mul hW).comp measurable_fst).ennreal_ofReal)
    have hN : Measurable fun q : ℝ × Rot => nBand (cutB ε (habLev q.1 j) ((2 : ℝ) ^ k) q.1)
        ((2 : ℝ) ^ k) := (measurable_nBand hB _).comp measurable_fst
    have h := measurable_of_nat1
      (N := fun q : ℝ × Rot => nBand (cutB ε (habLev q.1 j) ((2 : ℝ) ^ k) q.1) ((2 : ℝ) ^ k))
      (Φ := fun (n : ℕ) (q : ℝ × Rot) => ∑ m ∈ Finset.range n,
          slabQ (F.map (rotU q.2))
            (nuS (habLev q.1 j) (cutB ε (habLev q.1 j) ((2 : ℝ) ^ k) q.1 * 2 ^ m)
            (bandHi (cutB ε (habLev q.1 j) ((2 : ℝ) ^ k) q.1) ((2 : ℝ) ^ k) m)) ((2 : ℝ) ^ k) g0 g *
          ENNReal.ofReal ((cutB ε (habLev q.1 j) ((2 : ℝ) ^ k) q.1 * 2 ^ m)⁻¹ * Wv a C q.1 J j))
      hterm hN
    exact h

theorem measurable_YVt_tau_rot_fixed (t : ℝ) (F : HabFrame) (K J : ℕ) (ε : ℝ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => YVt t q.1 (F.map (rotU q.2)) K J ε g0 g := by
  unfold YVt YV
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ =>
    Measurable.ite ((measurableSet_isI ε k j).preimage measurable_fst) measurable_const
      (measurable_vKJ_tau_rot F J ε _ _ hg0 hg k j)

/-- **Piece `V`'s frame constant is `(τ, U)`-measurable** for measurable cut-offs `K`, `J`. -/
theorem measurable_YVt_tau_rot (t : ℝ) (F : HabFrame) {K J : ℝ → ℕ} (hK : Measurable K)
    (hJ : Measurable J) (ε : ℝ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => YVt t q.1 (F.map (rotU q.2)) (K q.1) (J q.1) ε g0 g := by
  have hN : Measurable fun q : ℝ × Rot => (K q.1, J q.1) :=
    (hK.comp measurable_fst).prodMk (hJ.comp measurable_fst)
  have h := measurable_of_nat_index (N := fun q : ℝ × Rot => (K q.1, J q.1))
    (fun (n : ℕ × ℕ) (q : ℝ × Rot) => YVt t q.1 (F.map (rotU q.2)) n.1 n.2 ε g0 g)
    (fun n => measurable_YVt_tau_rot_fixed t F n.1 n.2 ε hg0 hg) hN
  exact h

end MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D
