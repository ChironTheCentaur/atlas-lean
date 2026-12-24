/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutPlanes

/-!
# The suffix bound on the box mesh (Qiu, `sec:raw`, piece 3e-4a)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`. For the product cutoff `ψ = ∏_a ψ_{q,r',n'}(Z_a)` (`CutoffCalculus`) and an
axial suffix `w = e_l · 𝟙_U` whose labels sit a gap `G ≥ 4ℓ + 4S` above the rest in the `l`-th
coordinate (`S = r' + 2n' + q` bounds every support):

* `norm_suffix_le`: `|z_w − 1|^q |H_ψ(Y)| ≤ Bc (2^{3k}·2q/n' + q/2ℓ)^q`, from `binomial_cutoff`,
  the expansion of `(R_w − 1)^j ψ` into `≤ (2^{3k})^j` products whose sup norms multiply to
  `(2q/n')^j`, and the difference decay `((q−j)/2ℓ)^{q−j}` across the gap (`CutPlanes`);
* `norm_Hcut_le_of_margin`: when all `l`-th coordinates of distinct labels differ by `≥ G`, one
  of two consecutive threshold suffixes has `|z_w − 1| ≥ ‖ξ‖/(πn)`, so
  `|H_ψ(Y)| (‖ξ‖/(πn))^q ≤ Bc (2^{3k}·2q/n' + q/2ℓ)^q`.
-/

@[expose] public section

open MeasureTheory Finset

namespace StatMech.Ising.Scaling.CutSuffix

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.CutPlanes StatMech.Ising.Scaling.CutBound
open StatMech.Ising.Scaling.HcutSmeared StatMech.Ising.Scaling.CutoffBinomial
open StatMech.Ising.Scaling.RawDiffInversion StatMech.Ising.Scaling.CutGeometry
open StatMech.Ising.Scaling.SmearedObservables StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.CutoffCalculus

/-! ### Supports and `ℓ²` norms of the expanded cutoffs -/

theorem support_bdiff_pow (m : ℕ) (φ : ℤ →₀ ℂ) (S : ℤ) (h : ∀ z ∈ φ.support, |z| ≤ S) :
    ∀ z ∈ ((bdiff ^ m) φ).support, |z| ≤ S + m := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro z hz
    rw [Finsupp.mem_support_iff, pow_succ'] at hz
    change bdiff ((bdiff ^ m) φ) z ≠ 0 at hz
    rw [bdiff_apply] at hz
    push_cast
    by_cases h1 : ((bdiff ^ m) φ) (z - 1) = 0
    · rw [h1, zero_sub, neg_ne_zero] at hz
      have := ih z (Finsupp.mem_support_iff.2 hz); linarith
    · have := ih (z - 1) (Finsupp.mem_support_iff.2 h1)
      have h2 : |z| ≤ |z - 1| + 1 := by
        have := abs_add_le (z - 1) 1; simpa using this
      linarith

theorem support_cutoffFs (q r n : ℕ) : ∀ z ∈ (cutoffFs q r n).support, |z| ≤ r + 2 * n := by
  intro z hz
  have := support_cutoff_subset q r n (Finsupp.mem_support_iff.1 hz)
  rw [coe_Icc, Set.mem_Icc, ← abs_le] at this
  exact this

theorem card_symIcc_pi (S : ℤ) (hS : 0 ≤ S) :
    ((Fintype.piFinset fun _ : Fin 3 => Icc (-S) S).card : ℝ) = (2 * S + 1) ^ 3 := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  push_cast
  rw [show (((S + 1 - -S).toNat : ℕ) : ℝ) = ((S + 1 - -S : ℤ) : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg (by omega)]
  push_cast; ring

/-- The `ℓ²` norm of a per-point factor: support size times the product of the sup norms. -/
theorem l2_ptProd_le {k : ℕ} (φ : Fin (k * 3) → ℤ →₀ ℂ) (i : Fin k) (S : ℤ) (hS : 0 ≤ S)
    (s : Fin (k * 3) → ℝ) (hs : ∀ a z, ‖φ a z‖ ≤ s a)
    (hsupp : ∀ a, ∀ z ∈ (φ a).support, |z| ≤ S) :
    l2 (ptProd k φ i) ≤ Real.sqrt ((2 * S + 1) ^ 3) * ∏ l, s (finProdFinEquiv (i, l)) := by
  have hs0 : ∀ a, 0 ≤ s a := fun a => (norm_nonneg _).trans (hs a 0)
  have hsub : (ptProd k φ i).support ⊆ Fintype.piFinset fun _ : Fin 3 => Icc (-S) S := by
    intro z hz
    have hz' := Finsupp.support_onFinset_subset hz
    rw [Fintype.mem_piFinset] at hz' ⊢
    intro l
    rw [mem_Icc, ← abs_le]
    exact hsupp _ (z l) (hz' l)
  have hP : 0 ≤ ∏ l, s (finProdFinEquiv (i, l)) := prod_nonneg fun _ _ => hs0 _
  rw [l2, ← Real.sqrt_sq hP, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ z ∈ (ptProd k φ i).support, ‖ptProd k φ i z‖ ^ 2
      ≤ ∑ _z ∈ (Fintype.piFinset fun _ : Fin 3 => Icc (-S) S),
          (∏ l, s (finProdFinEquiv (i, l))) ^ 2 := by
        refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
        refine sum_le_sum fun z _ => ?_
        rw [ptProd_apply, norm_prod]
        exact pow_le_pow_left₀ (prod_nonneg fun _ _ => norm_nonneg _)
          (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => hs _ _) 2
    _ = (2 * S + 1) ^ 3 * (∏ l, s (finProdFinEquiv (i, l))) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast card_symIcc_pi S hS

theorem prod_l2_ptProd_le {k : ℕ} (φ : Fin (k * 3) → ℤ →₀ ℂ) (S : ℤ) (hS : 0 ≤ S)
    (s : Fin (k * 3) → ℝ) (hs : ∀ a z, ‖φ a z‖ ≤ s a)
    (hsupp : ∀ a, ∀ z ∈ (φ a).support, |z| ≤ S) :
    ∏ i, l2 (ptProd k φ i) ≤ Real.sqrt ((2 * S + 1) ^ 3) ^ k * ∏ a, s a := by
  have hs0 : ∀ a, 0 ≤ s a := fun a => (norm_nonneg _).trans (hs a 0)
  calc ∏ i, l2 (ptProd k φ i) ≤ ∏ i, (Real.sqrt ((2 * S + 1) ^ 3) *
        ∏ l, s (finProdFinEquiv (i, l))) :=
        prod_le_prod₀ (fun _ _ => l2_nonneg _) fun i _ => l2_ptProd_le φ i S hS s hs hsupp
    _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]

/-- A sum over a multiset of functions, each bounded at `Y`. -/
theorem norm_multiset_sum_apply_le {α β : Type*} (s : Multiset α) (F : α → β → ℂ) (Y : β)
    {B : ℝ} (h : ∀ m ∈ s, ‖F m Y‖ ≤ B) : ‖(s.map F).sum Y‖ ≤ Multiset.card s * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun m hm => h m (Multiset.mem_cons_of_mem hm)
    push_cast
    linarith [norm_add_le (F a Y) ((s.map F).sum Y)]

/-! ### The constant -/

theorem fixedRoot_one_mono {K n : ℕ} {p p' : ℝ} (hpp : p ≤ p') :
    fixedRoot 3 K n p 1 ≤ fixedRoot 3 K n p' 1 := by
  unfold fixedRoot
  refine Real.sqrt_le_sqrt ?_
  have h0 : 0 ≤ boxSum (critG 3) n := (critical_boxSum_pos (by norm_num) n).le
  gcongr

theorem fixedB_mul_le (K n a b : ℕ) :
    fixedB 3 K n a * fixedB 3 K n b ≤
      2 ^ (a + b + 2) * fixedRoot 3 K n ((2 * (a + b) : ℕ) : ℝ) 1 ^ (a + b) := by
  unfold fixedB
  have hR : ∀ m, 0 ≤ fixedRoot 3 K n m 1 := fun _ => Real.sqrt_nonneg _
  have ha : fixedRoot 3 K n ((2 * a : ℕ) : ℝ) 1 ≤ fixedRoot 3 K n ((2 * (a + b) : ℕ) : ℝ) 1 :=
    fixedRoot_one_mono (by exact_mod_cast (by omega : 2 * a ≤ 2 * (a + b)))
  have hb : fixedRoot 3 K n ((2 * b : ℕ) : ℝ) 1 ≤ fixedRoot 3 K n ((2 * (a + b) : ℕ) : ℝ) 1 :=
    fixedRoot_one_mono (by exact_mod_cast (by omega : 2 * b ≤ 2 * (a + b)))
  calc 2 ^ (a + 1) * fixedRoot 3 K n ((2 * a : ℕ) : ℝ) 1 ^ a *
        (2 ^ (b + 1) * fixedRoot 3 K n ((2 * b : ℕ) : ℝ) 1 ^ b)
      = 2 ^ (a + b + 2) * (fixedRoot 3 K n ((2 * a : ℕ) : ℝ) 1 ^ a *
          fixedRoot 3 K n ((2 * b : ℕ) : ℝ) 1 ^ b) := by ring
    _ ≤ 2 ^ (a + b + 2) * (fixedRoot 3 K n ((2 * (a + b) : ℕ) : ℝ) 1 ^ a *
          fixedRoot 3 K n ((2 * (a + b) : ℕ) : ℝ) 1 ^ b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (hR _) ha a)
          (pow_le_pow_left₀ (hR _) hb b) (pow_nonneg (hR _) _) (pow_nonneg (hR _) _))
          (by positivity)
    _ = _ := by rw [← pow_add]

/-- The support bound `S = r' + 2n' + q` of the expanded cutoffs. -/
def suppS (r' n' q : ℕ) : ℤ := r' + 2 * n' + q

/-- The constant of the suffix bound:
`fieldNorm⁻ᵏ · 2^{k+2} fixedRoot(K, n, 2k, 1)^k · ((2S+1)^3)^{k/2}`. -/
noncomputable def suffB (k K n r' n' q : ℕ) : ℝ :=
  (fieldNorm 3 n ^ k)⁻¹ * (2 ^ (k + 2) * fixedRoot 3 K n ((2 * k : ℕ) : ℝ) 1 ^ k) *
    Real.sqrt ((2 * suppS r' n' q + 1) ^ 3) ^ k

theorem suffB_nonneg (k K n r' n' q : ℕ) : 0 ≤ suffB k K n r' n' q := by
  unfold suffB
  have := Real.sqrt_nonneg (8 * ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ 3 * ((2 * k : ℕ) : ℝ) *
    boxSum (critG 3) n * 1)
  have h2 : 0 ≤ fieldNorm 3 n := Real.sqrt_nonneg _
  unfold fixedRoot
  positivity

/-- **The bound on one expanded term** across an axial gap. -/
theorem norm_term_le {k n : ℕ} (hn : 2 ≤ n) {q r' n' : ℕ} (hq : 1 ≤ q) (hqn : 2 * q ≤ n')
    (ξ : Fin (k * 3) → ℝ) (Y : Fin k → Site 3) (l : Fin 3) (U : Finset (Fin k)) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) (G : ℤ) (hG : 4 * (ℓ : ℤ) + 4 * suppS r' n' q ≤ G)
    (hgap : ∀ i ∈ U, ∀ i' ∈ Uᶜ, Y i' l + G ≤ Y i l) {K R : ℕ} (hR : R ≤ K * n)
    (hY : ∀ i (z : Site 3), (∀ l, |z l| ≤ suppS r' n' q) → Y i + z ∈ symBox 3 R)
    {j : ℕ} (hj : j ≤ q) {m : Fin (k * 3) → ℕ} (h1 : ∀ a, m a ≤ j)
    (hprod : ∏ a, (2 * q / n' : ℝ) ^ m a ≤
      (2 * q / n') ^ j * (max 1 (2 * q / n' : ℝ)) ^ ((k * 3 - 1) * j)) :
    ‖((shiftY (flatSite k (cutDir (Pi.single l 1) U)) - 1) ^ (q - j))
        (Hcut n ξ (flatCorr n k) (prodCut fun a => (bdiff ^ m a) (cutoffFs q r' n')))
        (flatSite k Y)‖ ≤
      suffB k K n r' n' q * (2 * q / n' : ℝ) ^ j * ((q : ℝ) / (2 * ℓ)) ^ (q - j) := by
  have hn' : 1 ≤ n' := by omega
  have hx : (0 : ℝ) ≤ 2 * q / n' := by positivity
  have hx1 : (2 * q / n' : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hqn
  set φ : Fin (k * 3) → ℤ →₀ ℂ := fun a => (bdiff ^ m a) (cutoffFs q r' n')
  have hsupp : ∀ a, ∀ z ∈ (φ a).support, |z| ≤ suppS r' n' q := by
    intro a z hz
    have := support_bdiff_pow (m a) (cutoffFs q r' n') (r' + 2 * n') (by
      intro z hz; have := support_cutoffFs q r' n' z hz; linarith) z hz
    unfold suppS
    have hma : (m a : ℤ) ≤ q := by exact_mod_cast (h1 a).trans hj
    linarith
  have hS : ∀ i, ∀ z ∈ (ptProd k φ i).support, ∀ l', |z l'| ≤ suppS r' n' q := by
    intro i z hz l'
    have hz' := Finsupp.support_onFinset_subset hz
    rw [Fintype.mem_piFinset] at hz'
    exact hsupp _ _ (hz' l')
  rw [prodCut_eq_ptCut]
  refine (norm_Hcut_diff_le_of_gap (b := Pi.single l 1) (c := l) (Or.inl rfl) hn ξ Y
    (ptProd k φ) U (suppS r' n' q) hS ℓ (q - j) hℓ G hG
    (fun i hi i' hi' => by simpa only [dotZ_single] using hgap i hi i' hi') hR
    (fun i z hz => hY i z (hS i z hz))).trans ?_
  have hS0 : 0 ≤ suppS r' n' q := by unfold suppS; positivity
  have hl2 := prod_l2_ptProd_le φ (suppS r' n' q) hS0 (fun a => (2 * q / n' : ℝ) ^ m a)
    (fun a z => norm_bdiff_pow_cutoffFs_le q r' n' hq hn' ((h1 a).trans hj) z) hsupp
  have hpow : ∏ a, (2 * q / n' : ℝ) ^ m a ≤ (2 * q / n' : ℝ) ^ j := by
    rw [max_eq_left hx1, one_pow, mul_one] at hprod; exact hprod
  have hFB := fixedB_mul_le K n Uᶜ.card U.card
  rw [card_compl_add_card, Fintype.card_fin] at hFB
  have hN : 0 ≤ (fieldNorm 3 n ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg (Real.sqrt_nonneg _) _)
  have hsq : 0 ≤ Real.sqrt ((2 * suppS r' n' q + 1) ^ 3) ^ k := pow_nonneg (Real.sqrt_nonneg _) _
  have hd : ((q - j : ℕ) : ℝ) / (2 * ℓ) ≤ (q : ℝ) / (2 * ℓ) := by
    gcongr; exact_mod_cast Nat.sub_le q j
  have hd0 : 0 ≤ ((q - j : ℕ) : ℝ) / (2 * ℓ) := by positivity
  have hFB0 : 0 ≤ fixedB 3 K n Uᶜ.card * fixedB 3 K n U.card :=
    mul_nonneg (fixedB_nonneg _ _ _ _) (fixedB_nonneg _ _ _ _)
  calc (fieldNorm 3 n ^ k)⁻¹ * (fixedB 3 K n Uᶜ.card * fixedB 3 K n U.card *
        ∏ i, l2 (ptProd k φ i)) * (((q - j : ℕ) : ℝ) / (2 * ℓ)) ^ (q - j)
      ≤ (fieldNorm 3 n ^ k)⁻¹ * ((2 ^ (k + 2) * fixedRoot 3 K n ((2 * k : ℕ) : ℝ) 1 ^ k) *
        (Real.sqrt ((2 * suppS r' n' q + 1) ^ 3) ^ k * (2 * q / n' : ℝ) ^ j)) *
          ((q : ℝ) / (2 * ℓ)) ^ (q - j) := by
        have hR0 : 0 ≤ 2 ^ (k + 2) * fixedRoot 3 K n ((2 * k : ℕ) : ℝ) 1 ^ k :=
          mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) _)
        refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hFB
          (hl2.trans (mul_le_mul_of_nonneg_left hpow hsq))
          (prod_nonneg fun _ _ => l2_nonneg _) hR0) hN)
          (pow_le_pow_left₀ hd0 hd _) (pow_nonneg hd0 _) ?_
        exact mul_nonneg hN (mul_nonneg hR0 (mul_nonneg hsq (by positivity)))
    _ = _ := by unfold suffB; ring

/-- The product cutoff `ψ = ∏_a ψ_{q,r',n'}(Z_a)`, equal to one on the box `|Z_a| ≤ r'`. -/
noncomputable def psiCut (k q r' n' : ℕ) : (Fin (k * 3) → ℤ) →₀ ℂ :=
  prodCut fun _ => cutoffFs q r' n'

theorem psiCut_eq_one (k q r' n' : ℕ) (Z : Fin (k * 3) → ℤ) (hZ : ∀ a, |Z a| ≤ r') :
    psiCut k q r' n' Z = 1 := by
  rw [psiCut, prodCut_apply]
  refine prod_eq_one fun a _ => ?_
  rw [cutoffFs_apply, cutoff_eq_one q r' n' (Z a) (hZ a), Complex.ofReal_one]

theorem flatSite_cutDir_zero_one {k : ℕ} (l : Fin 3) (U : Finset (Fin k)) (a : Fin (k * 3)) :
    flatSite k (cutDir (Pi.single l 1) U) a = 0 ∨ flatSite k (cutDir (Pi.single l 1) U) a = 1 := by
  simp only [flatSite, cutDir]
  split_ifs
  · by_cases h : (finProdFinEquiv.symm a).2 = l
    · right; rw [h, Pi.single_eq_same]
    · left; exact Pi.single_eq_of_ne h _
  · left; rfl

/-- **The suffix bound** (Qiu, `sec:raw`): `|z_w − 1|^q |H_ψ(Y)| ≤ Bc (2^{3k}·2q/n' + q/2ℓ)^q`
for an axial suffix `w = e_l 𝟙_U` across a gap. -/
theorem norm_suffix_le {k n : ℕ} (hn : 2 ≤ n) {q r' n' : ℕ} (hq : 1 ≤ q) (hqn : 2 * q ≤ n')
    (ξ : Fin (k * 3) → ℝ) (Y : Fin k → Site 3) (l : Fin 3) (U : Finset (Fin k)) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) (G : ℤ) (hG : 4 * (ℓ : ℤ) + 4 * suppS r' n' q ≤ G)
    (hgap : ∀ i ∈ U, ∀ i' ∈ Uᶜ, Y i' l + G ≤ Y i l) {K R : ℕ} (hR : R ≤ K * n)
    (hY : ∀ i (z : Site 3), (∀ l, |z l| ≤ suppS r' n' q) → Y i + z ∈ symBox 3 R) :
    ‖(zw n ξ (flatSite k (cutDir (Pi.single l 1) U)) - 1) ^ q *
        Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k Y)‖ ≤
      suffB k K n r' n' q * ((2 : ℝ) ^ (k * 3) * (2 * q / n') + q / (2 * ℓ)) ^ q := by
  set w := flatSite k (cutDir (Pi.single l 1) U) with hwdef
  set W : Finset (Fin (k * 3)) := univ.filter fun a => w a = 1
  have hwW : w = wvec W := eq_wvec_of_zero_one (flatSite_cutDir_zero_one l U)
  have hb := congrFun (binomial_cutoff n ξ (flatCorr n k) w q (psiCut k q r' n')) (flatSite k Y)
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hb
  rw [hb]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ range (q + 1),
      ‖((q.choose j : ℂ) • (-zw n ξ w) ^ j • ((shiftY w - 1) ^ (q - j))
          (Hcut n ξ (flatCorr n k) (((shiftPsi w - 1) ^ j) (psiCut k q r' n')))) (flatSite k Y)‖ ≤
        (q.choose j : ℝ) * (((2 : ℝ) ^ (k * 3)) ^ j *
          (suffB k K n r' n' q * (2 * q / n' : ℝ) ^ j * ((q : ℝ) / (2 * ℓ)) ^ (q - j))) := by
    intro j hj
    have hjq : j ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, norm_pow, norm_neg, norm_zw,
      one_pow, one_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨s, hcard, hexp, hs⟩ := cutoff_expansion q n' (fun _ => r') hq (by omega) W hjq
    have hexp' : ((shiftPsi w - 1) ^ j) (psiCut k q r' n') =
        (s.map fun m => prodCut fun a => (bdiff ^ m a) (cutoffFs q r' n')).sum := by
      rw [hwW]; exact hexp
    rw [hexp', map_multiset_sum, Multiset.map_map, map_multiset_sum, Multiset.map_map]
    refine (norm_multiset_sum_apply_le s _ _
      (B := suffB k K n r' n' q * (2 * q / n' : ℝ) ^ j * ((q : ℝ) / (2 * ℓ)) ^ (q - j))
      fun m hm => ?_).trans ?_
    · obtain ⟨h1, -, -, hprod, -⟩ := hs m hm
      exact norm_term_le hn hq hqn ξ Y l U ℓ hℓ G hG hgap hR hY hjq h1 hprod
    · refine mul_le_mul_of_nonneg_right ?_ ?_
      · exact_mod_cast hcard
      · have := suffB_nonneg k K n r' n' q; positivity
  refine (sum_le_sum hterm).trans_eq ?_
  rw [add_pow, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-! ### Two consecutive threshold suffixes -/

open Complex in
theorem two_div_pi_mul_abs_le (x : ℝ) (hx : |x| ≤ Real.pi) :
    2 / Real.pi * |x| ≤ ‖Complex.exp (I * x) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  have hπ := Real.pi_pos
  rcases le_total 0 x with h | h
  · have := Real.mul_le_sin (x := x / 2) (by linarith) (by rw [abs_of_nonneg h] at hx; linarith)
    rw [abs_of_nonneg h, abs_of_nonneg (by nlinarith [div_pos two_pos hπ])]
    nlinarith
  · have := Real.mul_le_sin (x := -x / 2) (by linarith) (by rw [abs_of_nonpos h] at hx; linarith)
    rw [show -x / 2 = -(x / 2) by ring, Real.sin_neg] at this
    rw [abs_of_nonpos h, abs_of_nonpos (by nlinarith [div_pos two_pos hπ])]
    nlinarith

theorem zw_add {D : ℕ} (n : ℕ) (ξ : Fin D → ℝ) (w w' : Fin D → ℤ) :
    zw n ξ (w + w') = zw n ξ w * zw n ξ w' := by
  rw [zw, zw, zw, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, add_div]
  push_cast; ring

theorem zw_single {D : ℕ} (n : ℕ) (ξ : Fin D → ℝ) (a : Fin D) :
    zw n ξ (Pi.single a 1) = Complex.exp (Complex.I * ((ξ a / n : ℝ) : ℂ)) := by
  rw [zw]
  congr 3
  rw [sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The two threshold suffixes at label `i` in coordinate `l` differ by `e_{(i,l)}`. -/
theorem flatSite_cutDir_thresholds {k : ℕ} (Y : Fin k → Site 3) (i : Fin k) (l : Fin 3)
    (hsep : ∀ i', i' ≠ i → Y i' l ≠ Y i l) :
    flatSite k (cutDir (Pi.single l 1) (univ.filter fun i' => Y i l ≤ Y i' l)) =
      flatSite k (cutDir (Pi.single l 1) (univ.filter fun i' => Y i l < Y i' l)) +
        Pi.single (finProdFinEquiv (i, l)) 1 := by
  funext a
  obtain ⟨⟨i', l'⟩, rfl⟩ := finProdFinEquiv.surjective a
  simp only [flatSite, cutDir, Equiv.symm_apply_apply, mem_filter, mem_univ, true_and,
    Pi.add_apply]
  by_cases hi : i' = i
  · subst hi
    simp only [le_refl, ite_true, lt_irrefl, ite_false, Pi.zero_apply, zero_add]
    by_cases hl : l' = l
    · subst hl; simp
    · have : finProdFinEquiv (i', l') ≠ finProdFinEquiv (i', l) := by
        intro h; exact hl (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
      rw [Pi.single_eq_of_ne this]; exact Pi.single_eq_of_ne hl _
  · have hne : finProdFinEquiv (i', l') ≠ finProdFinEquiv (i, l) := by
      intro h; exact hi (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
    rw [Pi.single_eq_of_ne hne, add_zero]
    have := hsep i' hi
    by_cases h : Y i l ≤ Y i' l
    · have h' : Y i l < Y i' l := lt_of_le_of_ne h (Ne.symm this)
      simp [h, h']
    · have h' : ¬ Y i l < Y i' l := fun h'' => h h''.le
      simp [h, h']

/-- **The decay at one configuration with separated coordinates** (Qiu, `sec:raw`): when every
`l`-th coordinate of distinct labels differs by at least the gap `G`, one of the two threshold
suffixes at the largest frequency has `|z_w − 1| ≥ ‖ξ‖/(πn)`. -/
theorem norm_Hcut_le_of_margin {k n : ℕ} (hn : 2 ≤ n) {q r' n' : ℕ} (hq : 1 ≤ q)
    (hqn : 2 * q ≤ n') (ξ : Fin (k * 3) → ℝ) (hξ : ∀ a, |ξ a| ≤ Real.pi * n)
    (Y : Fin k → Site 3) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (G : ℤ) (hG : 4 * (ℓ : ℤ) + 4 * suppS r' n' q ≤ G)
    (hsep : ∀ l, ∀ i i', i ≠ i' → G ≤ |Y i l - Y i' l|) {K R : ℕ} (hR : R ≤ K * n)
    (hY : ∀ i (z : Site 3), (∀ l, |z l| ≤ suppS r' n' q) → Y i + z ∈ symBox 3 R) :
    ‖Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k Y)‖ * (‖ξ‖ / (Real.pi * n)) ^ q ≤
      suffB k K n r' n' q * ((2 : ℝ) ^ (k * 3) * (2 * q / n') + q / (2 * ℓ)) ^ q := by
  have hπ := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by positivity
  have hRHS : 0 ≤ suffB k K n r' n' q * ((2 : ℝ) ^ (k * 3) * (2 * q / n') + q / (2 * ℓ)) ^ q :=
    mul_nonneg (suffB_nonneg _ _ _ _ _ _) (by positivity)
  have hG0 : 0 < G := by unfold suppS at hG; omega
  rcases isEmpty_or_nonempty (Fin (k * 3)) with hE | hE
  · have : ‖ξ‖ = 0 := by rw [norm_eq_zero]; exact Subsingleton.elim _ _
    rw [this, zero_div, zero_pow (by omega), mul_zero]; exact hRHS
  obtain ⟨a, ha⟩ := Finite.exists_max fun b => |ξ b|
  have hξa : ‖ξ‖ ≤ |ξ a| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun b => by
    rw [Real.norm_eq_abs]; exact ha b
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective a
  set U : Finset (Fin k) := univ.filter fun i' => Y i l ≤ Y i' l
  set V : Finset (Fin k) := univ.filter fun i' => Y i l < Y i' l
  have hsep' : ∀ i', i' ≠ i → Y i' l ≠ Y i l := fun i' h he => by
    have := hsep l i' i h; rw [he, sub_self, abs_zero] at this; omega
  have hgapU : ∀ i₁ ∈ U, ∀ i₂ ∈ Uᶜ, Y i₂ l + G ≤ Y i₁ l := by
    intro i₁ h₁ i₂ h₂
    simp only [U, mem_compl, mem_filter, mem_univ, true_and, not_le] at h₁ h₂
    have hne : i₁ ≠ i₂ := fun h => by subst h; omega
    have := hsep l i₁ i₂ hne
    rw [abs_of_pos (by omega)] at this; omega
  have hgapV : ∀ i₁ ∈ V, ∀ i₂ ∈ Vᶜ, Y i₂ l + G ≤ Y i₁ l := by
    intro i₁ h₁ i₂ h₂
    simp only [V, mem_compl, mem_filter, mem_univ, true_and, not_lt] at h₁ h₂
    have hne : i₁ ≠ i₂ := fun h => by subst h; omega
    have := hsep l i₁ i₂ hne
    rw [abs_of_pos (by omega)] at this; omega
  have hUV := flatSite_cutDir_thresholds Y i l hsep'
  set zU := zw n ξ (flatSite k (cutDir (Pi.single l 1) U))
  set zV := zw n ξ (flatSite k (cutDir (Pi.single l 1) V))
  have hz : zU = zV * Complex.exp (Complex.I * ((ξ (finProdFinEquiv (i, l)) / n : ℝ) : ℂ)) := by
    simp only [zU, zV]; rw [hUV, zw_add, zw_single]
  have hlow : 2 / Real.pi * |ξ (finProdFinEquiv (i, l)) / n| ≤ ‖zU - 1‖ + ‖zV - 1‖ := by
    refine (two_div_pi_mul_abs_le _ ?_).trans ?_
    · rw [abs_div, Nat.abs_cast, div_le_iff₀ hn0]; exact hξ _
    · have : zU - zV = zV * (Complex.exp (Complex.I * ((ξ (finProdFinEquiv (i, l)) / n : ℝ) : ℂ))
          - 1) := by rw [hz]; ring
      calc ‖Complex.exp (Complex.I * ((ξ (finProdFinEquiv (i, l)) / n : ℝ) : ℂ)) - 1‖
          = ‖zU - zV‖ := by rw [this, norm_mul, norm_zw, one_mul]
        _ = ‖(zU - 1) - (zV - 1)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
  have hbig : ‖ξ‖ / (Real.pi * n) ≤ ‖zU - 1‖ ∨ ‖ξ‖ / (Real.pi * n) ≤ ‖zV - 1‖ := by
    by_contra h
    push Not at h
    rw [abs_div, Nat.abs_cast] at hlow
    have h1 : 2 / Real.pi * (|ξ (finProdFinEquiv (i, l))| / n) = 2 * (|ξ (finProdFinEquiv (i, l))|
        / (Real.pi * n)) := by field_simp
    have h2 : ‖ξ‖ / (Real.pi * n) ≤ |ξ (finProdFinEquiv (i, l))| / (Real.pi * n) :=
      div_le_div_of_nonneg_right hξa (by positivity)
    linarith
  have key : ∀ W : Finset (Fin k), (∀ i₁ ∈ W, ∀ i₂ ∈ Wᶜ, Y i₂ l + G ≤ Y i₁ l) →
      ‖ξ‖ / (Real.pi * n) ≤ ‖zw n ξ (flatSite k (cutDir (Pi.single l 1) W)) - 1‖ →
      ‖Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k Y)‖ * (‖ξ‖ / (Real.pi * n)) ^ q ≤
        suffB k K n r' n' q * ((2 : ℝ) ^ (k * 3) * (2 * q / n') + q / (2 * ℓ)) ^ q := by
    intro W hW hzW
    refine le_trans ?_ (norm_suffix_le hn hq hqn ξ Y l W ℓ hℓ G hG hW hR hY)
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hzW q) (norm_nonneg _)
  rcases hbig with h | h
  · exact key U hgapU h
  · exact key V hgapV h

end StatMech.Ising.Scaling.CutSuffix
