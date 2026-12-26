/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3R4Y3D
public import MathlibExt.Analysis.Scattering.Chi3R4WavesProof3D
public import MathlibExt.Analysis.Scattering.Chi3R4Reduce3D

/-!
# χ⁽³⁾ Lemma T₂ glue: assembly of the normalized core

For a family (labels `lab r q`, polynomial polarizations `P r q`, waves `w L`) the configurations
are indexed by a row `r` and a rotation `m < 4`: the polarizations are `rot^m P`, normalized, with
slot `b` conjugated, and the waves are `-rot^m w` (slot `b`: `star (rot^m w)`). `core_of_family`
turns the block bounds into the core statement; `lemmaT2Core` picks family A or B by the size of
`s`, and `lemmaT2 : lemmaT2Stmt` follows from the reduction `lemmaT2_of_core`.
-/

@[expose] public section

open Complex

namespace MathlibExt.Analysis.Scattering.Chi3R4Core

open MathlibExt.Analysis.Scattering.Chi3Reflect3D MathlibExt.Analysis.Scattering.Chi3R4Coord
open MathlibExt.Analysis.Scattering.Chi3R4Inv MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.Chi3R4 MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-! ### Rotations -/

lemma rot_iter_apply2 (m : ℕ) (p : Fin 3 → ℂ) : rot^[m] p 2 = p 2 := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih]; rfl

lemma rot_iter_add (m : ℕ) (p q : Fin 3 → ℂ) :
    rot^[m] (fun i => p i + q i) = fun i => rot^[m] p i + rot^[m] q i := by
  induction m generalizing p q with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : rot (fun i => p i + q i) = fun i => rot p i + rot q i := by
      funext i; fin_cases i <;> simp [rot]; ring
    rw [this, ih]

lemma rot_iter_e3 (m : ℕ) (z : ℂ) : rot^[m] ![0, 0, z] = ![0, 0, z] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have : rot ![0, 0, z] = ![0, 0, z] := by funext i; fin_cases i <;> simp [rot]
    rw [this, ih]

lemma rot_iter_dot (m : ℕ) (p q : Fin 3 → ℂ) : ∑ i, rot^[m] p i * rot^[m] q i = ∑ i, p i * q i := by
  induction m generalizing p q with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    simp [rot, Fin.sum_univ_three]; ring

lemma rot_iter_nsq (m : ℕ) (p : Fin 3 → ℂ) : nsq (rot^[m] p) = nsq p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [nsq, rot, Fin.sum_univ_three]; ring

lemma nsq_star (p : Fin 3 → ℂ) : nsq (fun i => star (p i)) = nsq p := by
  simp [nsq]

lemma nsq_neg (p : Fin 3 → ℂ) : nsq (fun i => -p i) = nsq p := by
  simp [nsq]

lemma nsq_nonneg (p : Fin 3 → ℂ) : 0 ≤ nsq p := by
  unfold nsq; positivity

/-! ### Normalization -/

/-- `p / |p|`. -/
noncomputable def nz (p : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => (((√(nsq p))⁻¹ : ℝ) : ℂ) * p i

lemma nsq_smul (c : ℝ) (p : Fin 3 → ℂ) : nsq (fun i => (c : ℂ) * p i) = c ^ 2 * nsq p := by
  simp [nsq, Finset.mul_sum, mul_pow]

lemma nsq_nz {p : Fin 3 → ℂ} (hp : 0 < nsq p) : nsq (nz p) = 1 := by
  unfold nz; rw [nsq_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

lemma eq_smul_nz {p : Fin 3 → ℂ} (hp : 0 < nsq p) : p = fun i => ((√(nsq p) : ℝ) : ℂ) * nz p i := by
  funext i
  have h : (√(nsq p)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  simp only [nz, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ h, ofReal_one, one_mul]

lemma symT_smul (X : CTens4) (a b c d : ℝ) (pa pb pc p0 : Fin 3 → ℂ) :
    symT X (fun i => (a : ℂ) * pa i) (fun i => (b : ℂ) * pb i) (fun i => (c : ℂ) * pc i)
      (fun i => (d : ℂ) * p0 i) = (d * a * c * b : ℝ) * symT X pa pb pc p0 := by
  simp only [symT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [star_mul', Complex.star_def, conj_ofReal]
  push_cast; ring

lemma symT_unnorm (X : CTens4) {pa pb pc p0 : Fin 3 → ℂ} (ha : 0 < nsq pa) (hb : 0 < nsq pb)
    (hc : 0 < nsq pc) (h0 : 0 < nsq p0) :
    symT X pa pb pc p0 = ((√(nsq p0) * √(nsq pa) * √(nsq pc) * √(nsq pb) : ℝ) : ℂ) *
      symT X (nz pa) (nz pb) (nz pc) (nz p0) := by
  conv_lhs => rw [eq_smul_nz ha, eq_smul_nz hb, eq_smul_nz hc, eq_smul_nz h0]
  rw [symT_smul]

lemma sqrt_le_13_8 {x : ℝ} (hx : x ≤ 41 / 16) : √x ≤ 13 / 8 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩

/-! ### The row bound of one configuration and of one block -/

lemma star_star_fun (v : Fin 3 → ℂ) : star (fun i => star (v i)) = v := by
  funext i; simp

/-- One configuration: the unnormalized row is the tensor symbol of the normalized configuration,
times the four norms. -/
lemma rowL_le (X : CTens4) (hX : IsSymJL X) (P0 P1 P2 P3 : Fin 3 → ℂ)
    (h0 : 1 ≤ nsq P0 ∧ nsq P0 ≤ 41 / 16) (h1 : 1 ≤ nsq P1 ∧ nsq P1 ≤ 41 / 16)
    (h2 : 1 ≤ nsq P2 ∧ nsq P2 ≤ 41 / 16) (h3 : 1 ≤ nsq P3 ∧ nsq P3 ≤ 41 / 16) (m : ℕ) {B : ℝ}
    (hB : ‖symT X (nz (rot^[m] P1)) (nz fun i => star (rot^[m] P2 i)) (nz (rot^[m] P3))
      (nz (rot^[m] P0))‖ ≤ B) :
    ‖rowL (fco (rot^[m] P0)) (fco (rot^[m] P1)) (fco (rot^[m] P2)) (fco (rot^[m] P3)) (Yc X)‖ ≤
      (13 / 8) ^ 4 / 2 * B := by
  have e := symT_eq_cols hX (rot^[m] P1) (fun i => star (rot^[m] P2 i)) (rot^[m] P3) (rot^[m] P0)
  rw [star_star_fun] at e
  have n0 : nsq (rot^[m] P0) = nsq P0 := rot_iter_nsq m P0
  have n1 : nsq (rot^[m] P1) = nsq P1 := rot_iter_nsq m P1
  have n2 : nsq (fun i => star (rot^[m] P2 i)) = nsq P2 := by rw [nsq_star, rot_iter_nsq]
  have n3 : nsq (rot^[m] P3) = nsq P3 := rot_iter_nsq m P3
  rw [symT_unnorm X (by rw [n1]; linarith) (by rw [n2]; linarith) (by rw [n3]; linarith)
    (by rw [n0]; linarith), n0, n1, n2, n3] at e
  have hr : rowL (fco (rot^[m] P0)) (fco (rot^[m] P1)) (fco (rot^[m] P2)) (fco (rot^[m] P3)) (Yc X) =
      (1 / 2 : ℂ) * (((√(nsq P0) * √(nsq P1) * √(nsq P3) * √(nsq P2) : ℝ) : ℂ) *
        symT X (nz (rot^[m] P1)) (nz fun i => star (rot^[m] P2 i)) (nz (rot^[m] P3)) (nz (rot^[m] P0))) := by
    rw [e, rowL]; ring
  rw [hr, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have s0 := sqrt_le_13_8 h0.2
  have s1 := sqrt_le_13_8 h1.2
  have s2 := sqrt_le_13_8 h2.2
  have s3 := sqrt_le_13_8 h3.2
  have hBn : 0 ≤ ‖symT X (nz (rot^[m] P1)) (nz fun i => star (rot^[m] P2 i)) (nz (rot^[m] P3))
      (nz (rot^[m] P0))‖ := norm_nonneg _
  have hprod : √(nsq P0) * √(nsq P1) * √(nsq P3) * √(nsq P2) ≤ (13 / 8) ^ 4 := by
    have := Real.sqrt_nonneg (nsq P0); have := Real.sqrt_nonneg (nsq P1)
    have := Real.sqrt_nonneg (nsq P2); have := Real.sqrt_nonneg (nsq P3)
    calc √(nsq P0) * √(nsq P1) * √(nsq P3) * √(nsq P2) ≤ (13 / 8) * (13 / 8) * (13 / 8) * (13 / 8) := by
          gcongr
      _ = (13 / 8) ^ 4 := by ring
  have hB0 : 0 ≤ B := hBn.trans hB
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  calc 1 / 2 * (√(nsq P0) * √(nsq P1) * √(nsq P3) * √(nsq P2) * ‖symT X (nz (rot^[m] P1))
        (nz fun i => star (rot^[m] P2 i)) (nz (rot^[m] P3)) (nz (rot^[m] P0))‖) ≤
        1 / 2 * ((13 / 8) ^ 4 * B) := by gcongr
    _ = (13 / 8) ^ 4 / 2 * B := by ring

/-- One block: the C₄ average of the four rotated rows. -/
lemma rowBlk_le (cl : ℕ) (hcl : cl < 4) (P0 P1 P2 P3 : Fin 3 → ℂ) (Y : CTens4) {β : ℝ}
    (h : ∀ m < 4, ‖rowL (fco (rot^[m] P0)) (fco (rot^[m] P1)) (fco (rot^[m] P2)) (fco (rot^[m] P3)) Y‖ ≤ β) :
    ‖rowBlk cl (fco P0) (fco P1) (fco P2) (fco P3) Y‖ ≤ β := by
  rw [← avg_block cl hcl, norm_mul]
  have hs : ‖∑ m ∈ Finset.range 4, I ^ ((4 - cl) * m) *
      rowL (fco (rot^[m] P0)) (fco (rot^[m] P1)) (fco (rot^[m] P2)) (fco (rot^[m] P3)) Y‖ ≤ 4 * β := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range 4, ‖I ^ ((4 - cl) * m) *
          rowL (fco (rot^[m] P0)) (fco (rot^[m] P1)) (fco (rot^[m] P2)) (fco (rot^[m] P3)) Y‖ ≤
          ∑ m ∈ Finset.range 4, β := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
          exact h m (Finset.mem_range.1 hm)
      _ = 4 * β := by simp
  rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by simp]
  linarith

/-! ### From coordinate bounds to the Frobenius norm -/

lemma cover81 : ∀ a b c d : Fin 3, (a, b, c, d) ∈ cols54 ∨ (a, d, c, b) ∈ cols54 := by
  decide +kernel

lemma frob_of_Y (X : CTens4) (hX : IsSymJL X) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t ∈ cols54, ‖Yc X t.1 t.2.1 t.2.2.1 t.2.2.2‖ ≤ K) : √(frobSq X) ≤ 225 * K := by
  have hall : ∀ a b c d, ‖Yc X a b c d‖ ≤ K := by
    intro a b c d
    rcases cover81 a b c d with h1 | h1
    · exact h (a, b, c, d) h1
    · rw [Yc_symm hX]; exact h (a, d, c, b) h1
  have hsum : ∑ a, ∑ b, ∑ c, ∑ d, ‖Yc X a b c d‖ ^ 2 ≤ 81 * K ^ 2 := by
    calc ∑ a, ∑ b, ∑ c, ∑ d, ‖Yc X a b c d‖ ^ 2 ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, ∑ _c : Fin 3,
          ∑ _d : Fin 3, K ^ 2 := by
          gcongr with a _ b _ c _ d _; exact hall a b c d
      _ = 81 * K ^ 2 := by simp; ring
  have hf : frobSq X ≤ (225 * K) ^ 2 := by
    have := frob_le X
    unfold frobSq; nlinarith
  exact Real.sqrt_le_iff.2 ⟨by positivity, hf⟩

/-! ### The core statement from one family -/

lemma sq_sum_star (v : Fin 3 → ℂ) : ∑ i, star (v i) ^ 2 = star (∑ i, v i ^ 2) := by
  simp [Fin.sum_univ_three, star_pow]

lemma sum_sq_rot (m : ℕ) (v : Fin 3 → ℂ) : ∑ i, rot^[m] v i ^ 2 = ∑ i, v i ^ 2 := by
  simpa [pow_two] using rot_iter_dot m v v

theorem core_of_family (s : ℝ) (R : ℕ) (hR : 0 < R) (P : ℕ → ℕ → Fin 3 → ℂ) (w : ℕ → Fin 3 → ℂ)
    (lab : ℕ → ℕ → ℕ)
    (hunit : ∀ r < R, ∀ q < 4, ∑ i, w (lab r q) i ^ 2 = 1)
    (horth : ∀ r < R, ∀ q < 4, ∑ i, P r q i * w (lab r q) i = 0)
    (hsum : ∀ r < R, ∀ i, w (lab r 0) i + w (lab r 1) i + w (lab r 2) i + w (lab r 3) i =
      ![0, 0, (s : ℂ)] i)
    (hw : ∀ r < R, ∀ q < 4, nsq (w (lab r q)) ≤ (s + 2) ^ 2)
    (hP : ∀ r < R, ∀ q < 4, 1 ≤ nsq (P r q) ∧ nsq (P r q) ≤ 41 / 16)
    (hY : ∀ X : CTens4, IsSymJL X → ∀ β : ℝ, 0 ≤ β →
      (∀ r < R, ∀ cl < 4, ‖rowBlk cl (fco (P r 0)) (fco (P r 1)) (fco (P r 2)) (fco (P r 3)) (Yc X)‖ ≤ β) →
      ∀ t ∈ cols54, ‖Yc X t.1 t.2.1 t.2.2.1 t.2.2.2‖ ≤ 7406 * β) :
    ∃ n : ℕ, ∃ ζa ζb ζc ζ0 pa pb pc p0 : Fin n → Fin 3 → ℂ,
      (∀ r, IsAdm1 (ζa r) (pa r) ∧ IsAdm1 (ζb r) (pb r) ∧ IsAdm1 (ζc r) (pc r) ∧
        IsAdm1 (ζ0 r) (p0 r)) ∧
      (∀ r, freqK (ζa r) (ζb r) (ζc r) (ζ0 r) = ![0, 0, -((s : ℝ) : ℂ)]) ∧
      (∀ r, nsq (pa r) = 1 ∧ nsq (pb r) = 1 ∧ nsq (pc r) = 1 ∧ nsq (p0 r) = 1) ∧
      (∀ r, nsq (ζa r) ≤ (s + 2) ^ 2 ∧ nsq (ζb r) ≤ (s + 2) ^ 2 ∧
        nsq (ζc r) ≤ (s + 2) ^ 2 ∧ nsq (ζ0 r) ≤ (s + 2) ^ 2) ∧
      ∀ X : CTens4, IsSymJL X → ∀ B : ℝ, (∀ r, ‖symT X (pa r) (pb r) (pc r) (p0 r)‖ ≤ B) →
        Real.sqrt (frobSq X) ≤ KT * B := by
  -- configuration `j` is row `j / 4`, rotation `j % 4`
  have hr : ∀ j : Fin (R * 4), j.1 / 4 < R := fun j => by have := j.2; omega
  let W (j : Fin (R * 4)) (q : ℕ) : Fin 3 → ℂ := rot^[j.1 % 4] (w (lab (j.1 / 4) q))
  let Q (j : Fin (R * 4)) (q : ℕ) : Fin 3 → ℂ := rot^[j.1 % 4] (P (j.1 / 4) q)
  have hQpos : ∀ j q, q < 4 → 0 < nsq (Q j q) := fun j q hq => by
    simp only [Q, rot_iter_nsq]; linarith [(hP _ (hr j) q hq).1]
  have hQstar : ∀ j q, q < 4 → 0 < nsq (fun i => star (Q j q i)) := fun j q hq => by
    rw [nsq_star]; exact hQpos j q hq
  have hWunit : ∀ j q, q < 4 → ∑ i, W j q i ^ 2 = 1 := fun j q hq => by
    simp only [W, sum_sq_rot]; exact hunit _ (hr j) q hq
  have hWorth : ∀ j q, q < 4 → ∑ i, Q j q i * W j q i = 0 := fun j q hq => by
    simp only [W, Q, rot_iter_dot]; exact horth _ (hr j) q hq
  have adm_neg : ∀ j q, q < 4 → IsAdm1 (fun i => -W j q i) (nz (Q j q)) := fun j q hq => by
    refine ⟨by simpa [neg_sq] using hWunit j q hq, ?_⟩
    have := hWorth j q hq
    simp only [nz, Fin.sum_univ_three] at this ⊢
    linear_combination (-(((√(nsq (Q j q)))⁻¹ : ℝ) : ℂ)) * this
  have adm_star : ∀ j q, q < 4 → IsAdm1 (fun i => star (W j q i)) (nz fun i => star (Q j q i)) :=
    fun j q hq => by
    refine ⟨by rw [sq_sum_star, hWunit j q hq, star_one], ?_⟩
    have := congrArg star (hWorth j q hq)
    simp only [Fin.sum_univ_three, star_add, star_mul', star_zero] at this
    simp only [nz, Fin.sum_univ_three]
    linear_combination (((√(nsq (fun i => star (Q j q i))))⁻¹ : ℝ) : ℂ) * this
  refine ⟨R * 4, fun j => fun i => -W j 1 i, fun j => fun i => star (W j 2 i), fun j => fun i => -W j 3 i,
    fun j => fun i => -W j 0 i, fun j => nz (Q j 1), fun j => nz fun i => star (Q j 2 i),
    fun j => nz (Q j 3), fun j => nz (Q j 0), fun j => ⟨adm_neg j 1 (by norm_num),
      adm_star j 2 (by norm_num), adm_neg j 3 (by norm_num), adm_neg j 0 (by norm_num)⟩,
    fun j => ?_, fun j => ⟨nsq_nz (hQpos j 1 (by norm_num)), nsq_nz (hQstar j 2 (by norm_num)),
      nsq_nz (hQpos j 3 (by norm_num)), nsq_nz (hQpos j 0 (by norm_num))⟩, fun j => ?_, ?_⟩
  · -- the frequency
    have hs : (fun i => w (lab (j.1 / 4) 0) i + w (lab (j.1 / 4) 1) i + w (lab (j.1 / 4) 2) i +
        w (lab (j.1 / 4) 3) i) = ![0, 0, (s : ℂ)] := funext (hsum _ (hr j))
    have hrot := congrArg (rot^[j.1 % 4]) hs
    rw [rot_iter_e3, rot_iter_add, rot_iter_add, rot_iter_add] at hrot
    funext i
    have hi := congrFun hrot i
    simp only [freqK, star_star, W] at hi ⊢
    fin_cases i <;> simp at hi ⊢ <;> linear_combination -hi
  · -- sizes
    have h := fun q (hq : q < 4) => hw _ (hr j) q hq
    simp only [W, nsq_neg, nsq_star, rot_iter_nsq]
    exact ⟨h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 0 (by norm_num)⟩
  · -- the estimate
    intro X hX B hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, by omega⟩)
    have hrow : ∀ r < R, ∀ cl < 4,
        ‖rowBlk cl (fco (P r 0)) (fco (P r 1)) (fco (P r 2)) (fco (P r 3)) (Yc X)‖ ≤ (13 / 8) ^ 4 / 2 * B := by
      intro r hrR cl hcl
      refine rowBlk_le cl hcl _ _ _ _ _ fun m hm => ?_
      have hj : r * 4 + m < R * 4 := by omega
      have hBj := hB ⟨r * 4 + m, hj⟩
      have e1 : (r * 4 + m) / 4 = r := by omega
      have e2 : (r * 4 + m) % 4 = m := by omega
      simp only [Q, e1, e2] at hBj
      exact rowL_le X hX _ _ _ _ (hP r hrR 0 (by norm_num)) (hP r hrR 1 (by norm_num))
        (hP r hrR 2 (by norm_num)) (hP r hrR 3 (by norm_num)) m hBj
    have hYb := hY X hX _ (by positivity) hrow
    calc √(frobSq X) ≤ 225 * (7406 * ((13 / 8) ^ 4 / 2 * B)) := frob_of_Y X hX (by positivity) hYb
      _ ≤ KT * B := by unfold KT; nlinarith

/-! ### The two families -/

lemma getD_lt_of_all {l : List ℕ} {M : ℕ} (h : l.all (· < M) = true) (hM : 0 < M) (k : ℕ) :
    l.getD k 0 < M := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simpa using hM
  | some a =>
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    simpa using h a (List.mem_of_getElem? hk)

lemma getD_getD_lt {L : List (List ℕ)} {M : ℕ} (h : L.all (fun a => a.all (· < M)) = true) (hM : 0 < M)
    (i q : ℕ) : (L.getD i []).getD q 0 < M := by
  cases hi : L[i]? with
  | none =>
    have e : L.getD i [] = [] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [e]; simpa using hM
  | some a =>
    have e : L.getD i [] = a := by simp [List.getD_eq_getElem?_getD, hi]
    rw [e]; exact getD_lt_of_all (List.all_eq_true.1 h a (List.mem_of_getElem? hi)) hM q

lemma asgsA_shape : ∀ a ∈ Chi3FamA.asgs, a = [a.getD 0 0, a.getD 1 0, a.getD 2 0, a.getD 3 0] := by decide

lemma asgsB_shape : ∀ a ∈ Chi3FamB.asgs, a = [a.getD 0 0, a.getD 1 0, a.getD 2 0, a.getD 3 0] := by decide

lemma polA_nsq (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    ∀ L < 3, ∀ c < 2, 1 ≤ nsq (Chi3R4Waves.polA u L c) ∧ nsq (Chi3R4Waves.polA u L c) ≤ 41 / 16 := by
  intro L hL c hc
  have h2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  interval_cases L <;> interval_cases c <;> refine ⟨?_, ?_⟩ <;>
    norm_num [Chi3R4Waves.polA, pv, Chi3FamA.polT, peval, toC, nsq, Fin.sum_univ_three, Complex.sq_norm,
      Complex.normSq_apply] <;> nlinarith [sq_nonneg u, mul_nonneg hu0 hu0]

lemma polB_nsq (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    ∀ L < 4, ∀ c < 2, 1 ≤ nsq (Chi3R4Waves.polB v L c) ∧ nsq (Chi3R4Waves.polB v L c) ≤ 41 / 16 := by
  intro L hL c hc
  have h2 : v ^ 2 ≤ 1 / 4 := by nlinarith
  interval_cases L <;> interval_cases c <;> refine ⟨?_, ?_⟩ <;>
    norm_num [Chi3R4Waves.polB, pv, Chi3FamB.polT, peval, toC, nsq, Fin.sum_univ_three, Complex.sq_norm,
      Complex.normSq_apply] <;> nlinarith [sq_nonneg v, mul_nonneg hv0 hv0]

/-- The core statement at `s = sA u`, from family A. -/
theorem coreA (u : ℝ) (hu0' : 0 < u) (hu1 : u ≤ 1 / 2) :
    ∃ n : ℕ, ∃ ζa ζb ζc ζ0 pa pb pc p0 : Fin n → Fin 3 → ℂ,
      (∀ r, IsAdm1 (ζa r) (pa r) ∧ IsAdm1 (ζb r) (pb r) ∧ IsAdm1 (ζc r) (pc r) ∧
        IsAdm1 (ζ0 r) (p0 r)) ∧
      (∀ r, freqK (ζa r) (ζb r) (ζc r) (ζ0 r) = ![0, 0, -((Chi3R4Waves.sA u : ℝ) : ℂ)]) ∧
      (∀ r, nsq (pa r) = 1 ∧ nsq (pb r) = 1 ∧ nsq (pc r) = 1 ∧ nsq (p0 r) = 1) ∧
      (∀ r, nsq (ζa r) ≤ (Chi3R4Waves.sA u + 2) ^ 2 ∧ nsq (ζb r) ≤ (Chi3R4Waves.sA u + 2) ^ 2 ∧
        nsq (ζc r) ≤ (Chi3R4Waves.sA u + 2) ^ 2 ∧ nsq (ζ0 r) ≤ (Chi3R4Waves.sA u + 2) ^ 2) ∧
      ∀ X : CTens4, IsSymJL X → ∀ B : ℝ, (∀ r, ‖symT X (pa r) (pb r) (pc r) (p0 r)‖ ≤ B) →
        Real.sqrt (frobSq X) ≤ KT * B := by
  have hu0 : 0 ≤ u := hu0'.le
  obtain ⟨hU, hO, hS, hN⟩ := Chi3R4Waves.wavesA u hu0' hu1
  have hlab : ∀ r q, (Chi3FamA.asgs.getD (r / 16) []).getD q 0 < 3 := fun r q =>
    getD_getD_lt (by decide) (by norm_num) _ _
  refine core_of_family (Chi3R4Waves.sA u) 192 (by norm_num) (fun r q => pv (u : ℂ) (Chi3FamA.rowP r q))
    (Chi3R4Waves.wA u) (fun r q => (Chi3FamA.asgs.getD (r / 16) []).getD q 0)
    (fun r _ q _ => hU _ (hlab r q)) (fun r _ q _ => hO _ (hlab r q) _ (Nat.mod_lt _ (by norm_num)))
    ?_ (fun r _ q _ => hN _ (hlab r q))
    (fun r _ q _ => polA_nsq u hu0 hu1 _ (hlab r q) _ (Nat.mod_lt _ (by norm_num))) ?_
  · intro r hr i
    have hlen : r / 16 < Chi3FamA.asgs.length := by simp [Chi3FamA.asgs]; omega
    have hmem : Chi3FamA.asgs.getD (r / 16) [] ∈ Chi3FamA.asgs := by
      rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem _
    have h := hS _ hmem i
    rw [asgsA_shape _ hmem] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    rw [← h]; ring
  · intro X hX β hβ hrow t ht
    obtain h | h | h | h : chc t % 4 = 0 ∨ chc t % 4 = 1 ∨ chc t % 4 = 2 ∨ chc t % 4 = 3 := by omega
    · have hm : t ∈ Chi3LinkA0.colsB := List.mem_filter.2 ⟨ht, by simpa using h⟩
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm
      have hb := Chi3R4Y.blockY_A0 hu0 hu1 (Yc X) hβ
        (fun k _ => hrow _ (getD_lt_of_all (by decide : Chi3LinkA0.selL0.all (· < 192) = true) (by norm_num) k) 0 (by norm_num)) j
        (by rw [← Chi3LinkA0.colsB_length]; exact hj)
      rw [List.getD_eq_getElem _ _ hj, hjt] at hb
      refine hb.trans ?_
      push_cast; nlinarith
    · have hm : t ∈ Chi3LinkA1.colsB := List.mem_filter.2 ⟨ht, by simpa using h⟩
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm
      have hb := Chi3R4Y.blockY_A1 hu0 hu1 (Yc X) hβ
        (fun k _ => hrow _ (getD_lt_of_all (by decide : Chi3LinkA1.selL0.all (· < 192) = true) (by norm_num) k) 1 (by norm_num)) j
        (by rw [← Chi3LinkA1.colsB_length]; exact hj)
      rw [List.getD_eq_getElem _ _ hj, hjt] at hb
      refine hb.trans ?_
      push_cast; nlinarith
    · have hm : t ∈ Chi3LinkA2.colsB := List.mem_filter.2 ⟨ht, by simpa using h⟩
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm
      have hb := Chi3R4Y.blockY_A2 hu0 hu1 (Yc X) hβ
        (fun k _ => hrow _ (getD_lt_of_all (by decide : Chi3LinkA2.selL0.all (· < 192) = true) (by norm_num) k) 2 (by norm_num)) j
        (by rw [← Chi3LinkA2.colsB_length]; exact hj)
      rw [List.getD_eq_getElem _ _ hj, hjt] at hb
      refine hb.trans ?_
      push_cast; nlinarith
    · have hm : t ∈ Chi3LinkA3.colsB := List.mem_filter.2 ⟨ht, by simpa using h⟩
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm
      have hb := Chi3R4Y.blockY_A3 hu0 hu1 (Yc X) hβ
        (fun k _ => hrow _ (getD_lt_of_all (by decide : Chi3LinkA3.selL0.all (· < 192) = true) (by norm_num) k) 3 (by norm_num)) j
        (by rw [← Chi3LinkA3.colsB_length]; exact hj)
      rw [List.getD_eq_getElem _ _ hj, hjt] at hb
      refine hb.trans ?_
      push_cast; nlinarith

/-- The core statement at `s = sB v`, from family B. -/
theorem coreB (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    ∃ n : ℕ, ∃ ζa ζb ζc ζ0 pa pb pc p0 : Fin n → Fin 3 → ℂ,
      (∀ r, IsAdm1 (ζa r) (pa r) ∧ IsAdm1 (ζb r) (pb r) ∧ IsAdm1 (ζc r) (pc r) ∧
        IsAdm1 (ζ0 r) (p0 r)) ∧
      (∀ r, freqK (ζa r) (ζb r) (ζc r) (ζ0 r) = ![0, 0, -((Chi3R4Waves.sB v : ℝ) : ℂ)]) ∧
      (∀ r, nsq (pa r) = 1 ∧ nsq (pb r) = 1 ∧ nsq (pc r) = 1 ∧ nsq (p0 r) = 1) ∧
      (∀ r, nsq (ζa r) ≤ (Chi3R4Waves.sB v + 2) ^ 2 ∧ nsq (ζb r) ≤ (Chi3R4Waves.sB v + 2) ^ 2 ∧
        nsq (ζc r) ≤ (Chi3R4Waves.sB v + 2) ^ 2 ∧ nsq (ζ0 r) ≤ (Chi3R4Waves.sB v + 2) ^ 2) ∧
      ∀ X : CTens4, IsSymJL X → ∀ B : ℝ, (∀ r, ‖symT X (pa r) (pb r) (pc r) (p0 r)‖ ≤ B) →
        Real.sqrt (frobSq X) ≤ KT * B := by
  obtain ⟨hU, hO, hS, hN⟩ := Chi3R4Waves.wavesB v hv0 hv1
  have hlab : ∀ r q, (Chi3FamB.asgs.getD (r / 16) []).getD q 0 < 4 := fun r q =>
    getD_getD_lt (by decide) (by norm_num) _ _
  refine core_of_family (Chi3R4Waves.sB v) 384 (by norm_num) (fun r q => pv (v : ℂ) (Chi3FamB.rowP r q))
    (Chi3R4Waves.wB v) (fun r q => (Chi3FamB.asgs.getD (r / 16) []).getD q 0)
    (fun r _ q _ => hU _ (hlab r q)) (fun r _ q _ => hO _ (hlab r q) _ (Nat.mod_lt _ (by norm_num)))
    ?_ (fun r _ q _ => hN _ (hlab r q))
    (fun r _ q _ => polB_nsq v hv0 hv1 _ (hlab r q) _ (Nat.mod_lt _ (by norm_num))) ?_
  · intro r hr i
    have hlen : r / 16 < Chi3FamB.asgs.length := by simp [Chi3FamB.asgs]; omega
    have hmem : Chi3FamB.asgs.getD (r / 16) [] ∈ Chi3FamB.asgs := by
      rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem _
    have h := hS _ hmem i
    rw [asgsB_shape _ hmem] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    rw [← h]; ring
  · intro X hX β hβ hrow t ht
    obtain h | h | h | h : chc t % 4 = 0 ∨ chc t % 4 = 1 ∨ chc t % 4 = 2 ∨ chc t % 4 = 3 := by omega
    · have hm : t ∈ Chi3LinkB0.colsB := List.mem_filter.2 ⟨ht, by simpa using h⟩
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm
      have hb := Chi3R4Y.blockY_B0 hv0 hv1 (Yc X) hβ
        (fun k _ => hrow _ (getD_lt_of_all (by decide : Chi3LinkB0.selL0.all (· < 384) = true) (by norm_num) k) 0 (by norm_num)) (fun k _ => hrow _ (getD_lt_of_all (by decide : Chi3LinkB0.selL1.all (· < 384) = true) (by norm_num) k) 0 (by norm_num)) j
        (by rw [← Chi3LinkB0.colsB_length]; exact hj)
      rw [List.getD_eq_getElem _ _ hj, hjt] at hb
      refine hb.trans ?_
      push_cast; nlinarith
    · have hm : t ∈ Chi3LinkB1.colsB := List.mem_filter.2 ⟨ht, by simpa using h⟩
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm
      have hb := Chi3R4Y.blockY_B1 hv0 hv1 (Yc X) hβ
        (fun k _ => hrow _ (getD_lt_of_all (by decide : Chi3LinkB1.selL0.all (· < 384) = true) (by norm_num) k) 1 (by norm_num)) j
        (by rw [← Chi3LinkB1.colsB_length]; exact hj)
      rw [List.getD_eq_getElem _ _ hj, hjt] at hb
      refine hb.trans ?_
      push_cast; nlinarith
    · have hm : t ∈ Chi3LinkB2.colsB := List.mem_filter.2 ⟨ht, by simpa using h⟩
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm
      have hb := Chi3R4Y.blockY_B2 hv0 hv1 (Yc X) hβ
        (fun k _ => hrow _ (getD_lt_of_all (by decide : Chi3LinkB2.selL0.all (· < 384) = true) (by norm_num) k) 2 (by norm_num)) j
        (by rw [← Chi3LinkB2.colsB_length]; exact hj)
      rw [List.getD_eq_getElem _ _ hj, hjt] at hb
      refine hb.trans ?_
      push_cast; nlinarith
    · have hm : t ∈ Chi3LinkB3.colsB := List.mem_filter.2 ⟨ht, by simpa using h⟩
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm
      have hb := Chi3R4Y.blockY_B3 hv0 hv1 (Yc X) hβ
        (fun k _ => hrow _ (getD_lt_of_all (by decide : Chi3LinkB3.selL0.all (· < 384) = true) (by norm_num) k) 3 (by norm_num)) j
        (by rw [← Chi3LinkB3.colsB_length]; exact hj)
      rw [List.getD_eq_getElem _ _ hj, hjt] at hb
      refine hb.trans ?_
      push_cast; nlinarith

/-! ### Lemma T₂ -/

/-- **Lemma T₂, normalized core**: family A for `s ≥ √2/4`, family B below. -/
theorem lemmaT2Core : lemmaT2CoreStmt := by
  intro s hs
  by_cases h : √2 / 4 ≤ s
  · obtain ⟨u, hu0, hu1, rfl⟩ := Chi3R4Waves.cover.1 s h
    exact coreA u hu0 hu1
  · have h2 : √2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    obtain ⟨v, hv0, hv1, rfl⟩ := Chi3R4Waves.cover.2 s hs (by linarith)
    exact coreB v hv0 hv1

/-- **Lemma T₂ (R4 export), proved.** -/
theorem lemmaT2 : lemmaT2Stmt := lemmaT2_of_core lemmaT2Core

end MathlibExt.Analysis.Scattering.Chi3R4Core
