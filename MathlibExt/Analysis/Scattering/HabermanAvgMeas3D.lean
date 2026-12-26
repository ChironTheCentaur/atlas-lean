/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D

/-!
# Unbounded magnetic stability: `(τ, U)`-measurability of the frame constants of `II` and `IV`

The bad set of the averaged Lemma aq is a Markov set in `(τ, U)`, so the frame constants
`Yq τ (F.map (rotU U)) (K τ) (J τ) ε g0 g` (piece `II`) and
`YIVq τ (F.map (rotU U)) (range (K τ + 1)) (J τ) ε g0 g` (piece `IV`) must be jointly measurable
in `(τ, U)` with `τ`-dependent ladder cut-offs `K`, `J : ℝ → ℕ`. They are, for measurable `K`, `J`:
the cut modulus is a measurable function of `τ`, the case split `isI` is a measurable condition
in `τ`, and the countable choice of `(K τ, J τ)` is handled by
`measurable_from_prod_countable_right`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgMeas3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `cutL2` with a `τ`-dependent (measurable) modulus is jointly measurable in `(τ, U)`. -/
theorem measurable_cutL2_tau_rot_nu (F : HabFrame) {ν : ℝ → ℝ} (hν : Measurable ν)
    {G : R3 → ℂ} (hG1 : Integrable G) (hG2 : MemLp G 2) (hGm : Measurable G) :
    Measurable fun q : ℝ × Rot => cutL2 q.1 (F.map (rotU q.2)) (ν q.1) G := by
  have hh : Measurable fun ξ => ‖G ξ‖ₑ ^ 2 := hGm.eNorm.pow_const 2
  have hc : Continuous fun p : (ℝ × Rot) × R3 => habMod p.1.1 F (rotU p.1.2⁻¹ (freq p.2)) :=
    (continuous_habMod_tau F).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_rotU_inv_apply.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.const_smul (2 * Real.pi)))))
  have hS : MeasurableSet
      {p : (ℝ × Rot) × R3 | habMod p.1.1 F (rotU p.1.2⁻¹ (freq p.2)) ≤ ν p.1.1} :=
    measurableSet_le hc.measurable (hν.comp (measurable_fst.comp measurable_fst))
  have hfm : Measurable (Function.uncurry fun (q : ℝ × Rot) (ξ : R3) =>
      {x : R3 | habMod q.1 F x ≤ ν q.1}.indicator 1 ((rotU q.2).symm (freq ξ)) * ‖G ξ‖ₑ ^ 2) := by
    have e : (Function.uncurry fun (q : ℝ × Rot) (ξ : R3) =>
        {x : R3 | habMod q.1 F x ≤ ν q.1}.indicator (1 : R3 → ℝ≥0∞) ((rotU q.2).symm (freq ξ))) =
        {p : (ℝ × Rot) × R3 | habMod p.1.1 F (rotU p.1.2⁻¹ (freq p.2)) ≤ ν p.1.1}.indicator 1 := by
      funext p
      by_cases hx : habMod p.1.1 F (rotU p.1.2⁻¹ (freq p.2)) ≤ ν p.1.1
      · simp only [Function.uncurry]
        rw [indicator_of_mem (by exact hx), indicator_of_mem (by exact hx)]; rfl
      · simp only [Function.uncurry]
        rw [indicator_of_notMem (by exact hx), indicator_of_notMem (by exact hx)]
    have h1 : Measurable (Function.uncurry fun (q : ℝ × Rot) (ξ : R3) =>
        {x : R3 | habMod q.1 F x ≤ ν q.1}.indicator (1 : R3 → ℝ≥0∞)
          ((rotU q.2).symm (freq ξ))) := by
      rw [e]; exact measurable_one.indicator hS
    exact h1.mul (hh.comp measurable_snd)
  have e : (fun q : ℝ × Rot => cutL2 q.1 (F.map (rotU q.2)) (ν q.1) G) = fun q =>
      (∫⁻ ξ, {x : R3 | habMod q.1 F x ≤ ν q.1}.indicator 1 ((rotU q.2).symm (freq ξ)) *
        ‖G ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    funext q
    rw [cutL2_eq_rpow _ hG1 hG2]
    congr 1
    exact lintegral_congr fun ξ => lowSet_map_indicator q.1 (ν q.1) F q.2 _ ξ
  rw [e]
  exact (hfm.lintegral_prod_right').pow_const _

theorem measurable_qFac_tau_rot_nu (F : HabFrame) {ν : ℝ → ℝ} (hν : Measurable ν) (k : ℕ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => qFac q.1 (F.map (rotU q.2)) (ν q.1) k g0 g := by
  have h0 := measurable_cutL2_tau_rot_nu F hν (integrable_qG0 k hg0) (memLp_two_qG0 k hg0)
    (continuous_qG0 k hg0).measurable
  have hi := fun i => measurable_cutL2_tau_rot_nu F hν (integrable_qGi k hg i)
    (memLp_two_qGi k hg i) (continuous_qGi k hg i).measurable
  unfold qFac
  exact h0.add (Finset.measurable_sum _ fun i _ => hi i)

theorem measurable_habLev (j : ℕ) : Measurable fun τ : ℝ => habLev τ j := by
  unfold habLev; exact measurable_id.div_const _

theorem measurable_cutA (ε lam : ℝ) : Measurable fun τ : ℝ => cutA ε lam τ := by
  unfold cutA; exact (measurable_id.pow_const _).const_mul _

theorem measurableSet_isI (ε : ℝ) (k j : ℕ) : MeasurableSet {τ : ℝ | isI ε τ k j} :=
  measurableSet_le (measurable_cutA ε _) (measurable_habLev j)

theorem measurable_shellR (J j : ℕ) : Measurable fun τ : ℝ => shellR τ J j := by
  unfold shellR
  split_ifs
  · exact ((((measurable_id.mul (measurable_habLev j)).const_div 2).pow_const _)).ennreal_ofReal
  · exact (measurable_id.inv.ennreal_ofReal).pow_const _

theorem measurable_nuII (j : ℕ) : Measurable fun τ : ℝ => nuII τ j := by
  unfold nuII; exact (measurable_habLev j).add ((measurable_habLev j).const_mul _)

theorem measurable_nuIV (ε : ℝ) (k j : ℕ) : Measurable fun τ : ℝ => nuIV τ ε k j := by
  unfold nuIV cutB
  have hl := measurable_habLev j
  exact hl.add (((hl.max (measurable_const.min
    (((hl.pow_const _).mul (measurable_id.pow_const _)).mul measurable_const)))).const_mul _)

/-- One ladder term of `II`/`IV` with a measurable modulus, jointly measurable in `(τ, U)`. -/
theorem measurable_term_tau_rot (F : HabFrame) (ε : ℝ) (J k j : ℕ) {ν : ℝ → ℝ}
    (hν : Measurable ν) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => if isI ε q.1 k j then 0 else
      qFac q.1 (F.map (rotU q.2)) (ν q.1) k g0 g * shellR q.1 J j := by
  refine Measurable.ite ((measurableSet_isI ε k j).preimage measurable_fst) measurable_const ?_
  exact (measurable_qFac_tau_rot_nu F hν k hg0 hg).mul ((measurable_shellR J j).comp measurable_fst)

theorem measurable_Yq_tau_rot_fixed (F : HabFrame) (K J : ℕ) (ε : ℝ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => Yq q.1 (F.map (rotU q.2)) K J ε g0 g := by
  unfold Yq YqS
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ =>
    measurable_term_tau_rot F ε J k j (measurable_nuII j) hg0 hg

theorem measurable_YIVq_tau_rot_fixed (F : HabFrame) (K J : ℕ) (ε : ℝ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => YIVq q.1 (F.map (rotU q.2)) (Finset.range (K + 1)) J ε g0 g := by
  unfold YIVq
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ =>
    measurable_term_tau_rot F ε J k j (measurable_nuIV ε k j) hg0 hg

/-- A family indexed by `ℕ × ℕ`, each member measurable, evaluated at measurable indices. -/
theorem measurable_of_nat_index {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Φ : ℕ × ℕ → α → β) (hΦ : ∀ n, Measurable (Φ n)) {N : α → ℕ × ℕ} (hN : Measurable N) :
    Measurable fun a => Φ (N a) a := by
  have h : Measurable fun p : (ℕ × ℕ) × α => Φ p.1 p.2 :=
    measurable_from_prod_countable_right fun n => hΦ n
  exact h.comp (hN.prodMk measurable_id)

/-- **Piece `II`'s frame constant is `(τ, U)`-measurable** for measurable cut-offs `K`, `J`. -/
theorem measurable_Yq_tau_rot (F : HabFrame) {K J : ℝ → ℕ} (hK : Measurable K)
    (hJ : Measurable J) (ε : ℝ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => Yq q.1 (F.map (rotU q.2)) (K q.1) (J q.1) ε g0 g := by
  have hN : Measurable fun q : ℝ × Rot => (K q.1, J q.1) :=
    (hK.comp measurable_fst).prodMk (hJ.comp measurable_fst)
  have h := measurable_of_nat_index (N := fun q : ℝ × Rot => (K q.1, J q.1))
    (fun (n : ℕ × ℕ) (q : ℝ × Rot) => Yq q.1 (F.map (rotU q.2)) n.1 n.2 ε g0 g)
    (fun n => measurable_Yq_tau_rot_fixed F n.1 n.2 ε hg0 hg) hN
  exact h

/-- **Piece `IV`'s frame constant is `(τ, U)`-measurable** for measurable cut-offs `K`, `J`. -/
theorem measurable_YIVq_tau_rot (F : HabFrame) {K J : ℝ → ℕ} (hK : Measurable K)
    (hJ : Measurable J) (ε : ℝ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot =>
      YIVq q.1 (F.map (rotU q.2)) (Finset.range (K q.1 + 1)) (J q.1) ε g0 g := by
  have hN : Measurable fun q : ℝ × Rot => (K q.1, J q.1) :=
    (hK.comp measurable_fst).prodMk (hJ.comp measurable_fst)
  have h := measurable_of_nat_index (N := fun q : ℝ × Rot => (K q.1, J q.1))
    (fun (n : ℕ × ℕ) (q : ℝ × Rot) =>
      YIVq q.1 (F.map (rotU q.2)) (Finset.range (n.1 + 1)) n.2 ε g0 g)
    (fun n => measurable_YIVq_tau_rot_fixed F n.1 n.2 ε hg0 hg) hN
  exact h

end MathlibExt.Analysis.Scattering.HabermanAvgMeas3D
