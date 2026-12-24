/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.FreeLayers
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.FejerKernel
import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity

/-!
# Monotonicity of the Fourier transform of the free Ising two-point function

Let `G = freePhysTwoPoint d β` be summable, `β ≥ 0`, and
`shat d β q = ∑_x G x cos (q · x)` on the torus. We prove

* `shat_nonneg`: `shat ≥ 0`;
* `shat_mono`: `shat` is monotone in every `cos (q i)`, so on `[-π, π]^d` it decreases in `|q i|`;
* `shat_mul_mono`: `(1 - cos (q i)) shat q` is antitone in `cos (q i)`;
* `shat_half`: if `q (j + 1) = 0`, then `shat q ≤ 2 shat q'`, where `q'` has both coordinates `0`
  and `j + 1` equal to `q 0 / 2`;
* `shat_axis_le`: `shat (a e_i) ≤ 2 ^ D shat ((a / 2 ^ D) (1, …, 1))` for `d = D + 1`, `|a| ≤ π`.

The first three come from reflections in coordinate planes, through the cosine series of the layer
sums. The fourth uses the planes `x_0 - x_{j+1} = n`: the even heights select
`shat q + shat (q + π (e_0 + e_{j+1}))`, which is monotone in `cos (q 0 - q (j + 1))` when
`q 0 + q (j + 1)` is fixed. This replaces the comparison of the axis with the diagonal in
Aizenman–Duminil-Copin (arXiv:1912.07973, Section 5) and has no error term.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset Filter Topology
open StatMech.Lattice StatMech.Ising.Triviality StatMech.Ising.Scaling

variable {d D : ℕ} {β : ℝ}

/-- The cosine transform of the free two-point function. -/
noncomputable def shat (d : ℕ) (β : ℝ) (q : Fin d → ℝ) : ℝ := fourierCos (freePhysTwoPoint d β) q

/-- Heights and points of the layers over `x_0 = h v` enumerate `ℤ^(D+1)`. -/
def layerEquiv (h : (Fin D → ℤ) → ℤ) : ℤ × (Fin D → ℤ) ≃ (Fin (D + 1) → ℤ) where
  toFun p := layerPt h p.1 p.2
  invFun x := (x 0 - h (Fin.tail x), Fin.tail x)
  left_inv p := by
    have : Fin.tail (layerPt h p.1 p.2) = p.2 := rfl
    simp [this]
  right_inv x := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · rfl

lemma summable_layerG (h : (Fin D → ℤ) → ℤ) (hS : Summable (freePhysTwoPoint (D + 1) β)) :
    Summable fun p : ℤ × (Fin D → ℤ) => layerG D β h p.1 p.2 :=
  (layerEquiv h).summable_iff.mpr hS

lemma dotZ_layerPt (q : Fin (D + 1) → ℝ) (h : (Fin D → ℤ) → ℤ) (n : ℤ) (v : Fin D → ℤ) :
    dotZ q (layerPt h n v) = q 0 * (n + h v) + dotZ (Fin.tail q) v := by
  simp [dotZ, Fin.sum_univ_succ, Fin.tail]

/-- `shat` summed over layers. -/
lemma shat_eq_tsum_layers (h : (Fin D → ℤ) → ℤ) (hS : Summable (freePhysTwoPoint (D + 1) β))
    (q : Fin (D + 1) → ℝ) :
    shat (D + 1) β q = ∑' n : ℤ, ∑' v, layerG D β h n v *
      Real.cos (q 0 * (n + h v) + dotZ (Fin.tail q) v) := by
  rw [shat, fourierCos, ← (layerEquiv h).tsum_eq]
  simp only [layerEquiv, Equiv.coe_fn_mk, dotZ_layerPt]
  exact (summable_phase (summable_layerG h hS) _).tsum_prod

/-! ### Coordinate planes -/

/-- `f` is summable with nonnegative Hankel forms: the input of the cosine series bounds. -/
structure CosAdmissible (f : ℕ → ℝ) : Prop where
  /-- Summability. -/
  summable : Summable f
  /-- The Hankel form of `f`. -/
  hankel : HankelNonneg f
  /-- The Hankel form of the shift of `f`. -/
  hankel_succ : HankelNonneg fun n => f (n + 1)

/-- In the coordinate `0`, `shat` is the cosine series of the layer sums. -/
lemma shat_axis_zero (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint (D + 1) β))
    (q : Fin (D + 1) → ℝ) :
    ∃ f : ℕ → ℝ, CosAdmissible f ∧ ∀ k, shat (D + 1) β (Function.update q 0 k) = cosSum f k := by
  have hΦ := summable_layerG (D := D) 0 hS
  have hlay : ∀ n : ℤ, Summable (layerG D β 0 n) := fun n => hΦ.prod_factor n
  refine ⟨layerSum (fun n : ℕ => layerG D β 0 n) (Fin.tail q) 0,
    ⟨summable_layerSum hΦ, fun M c => ?_, fun M c => ?_⟩, fun k => ?_⟩
  · exact hankel_layerSum (a := id) (fun n => hlay n) (layerRP_site hβ id) (by simp [dotZ]) M c
  · have h := hankel_layerSum (a := id) (fun n => hlay _) (layerRP_bond (D := D) hβ id)
      (Q := Fin.tail q) (s := 0) (by simp [dotZ]) M c
    simpa [layerSum] using h
  · rw [shat_eq_tsum_layers 0 hS, ← tsum_layers (b := 0) hΦ (fun n v => ?_) (by simp [dotZ])]
    · refine tsum_congr fun n => tsum_congr fun v => ?_
      have : Fin.tail (Function.update q 0 k) = Fin.tail q := Fin.tail_update_zero q k
      simp [this]
    · refine le_antisymm (freePhysTwoPoint_le_of_abs_le hβ fun i => ?_)
        (freePhysTwoPoint_le_of_abs_le hβ fun i => ?_) <;>
      refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- `shat` is symmetric in the coordinates. -/
lemma shat_comp_swap (hβ : 0 ≤ β) (q : Fin d → ℝ) (i j : Fin d) :
    shat d β (fun k => q (Equiv.swap i j k)) = shat d β q := by
  rw [shat, fourierCos, ← (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun x => ?_
  have h1 : (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl ℤ)) x =
      fun k => x (Equiv.swap i j k) := by
    funext k; simp [Equiv.arrowCongr]
  rw [h1, freePhysTwoPoint_comp_swap hβ]
  congr 2
  exact Equiv.sum_comp (Equiv.swap i j) (fun k => q k * (x k : ℝ))

/-- In each coordinate, `shat` is an admissible cosine series. -/
lemma shat_axis (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint d β)) (q : Fin d → ℝ) (i : Fin d) :
    ∃ f : ℕ → ℝ, CosAdmissible f ∧ ∀ k, shat d β (Function.update q i k) = cosSum f k := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by have := i.pos; omega⟩
  obtain ⟨f, hf, h⟩ := shat_axis_zero hβ hS fun k => q (Equiv.swap 0 i k)
  refine ⟨f, hf, fun k => ?_⟩
  rw [← h, ← shat_comp_swap hβ _ 0 i]
  congr 1
  funext l
  by_cases hl : l = 0
  · subst hl; simp
  · by_cases hi : l = i
    · subst hi
      simp only [Equiv.swap_apply_right, Function.update_of_ne hl, Function.update_apply]
      split_ifs with h0
      · exact absurd h0.symm hl
      · rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hl hi, Function.update_of_ne hi, Function.update_of_ne hl,
        Equiv.swap_apply_of_ne_of_ne hl hi]

theorem shat_nonneg (hβ : 0 ≤ β) (hd : 0 < d) (hS : Summable (freePhysTwoPoint d β))
    (q : Fin d → ℝ) : 0 ≤ shat d β q := by
  obtain ⟨f, hf, h⟩ := shat_axis hβ hS q ⟨0, hd⟩
  have := h (q ⟨0, hd⟩)
  rw [Function.update_eq_self] at this
  rw [this]
  exact cosSum_nonneg hf.summable hf.hankel hf.hankel_succ _

/-- Monotonicity in one coordinate. -/
lemma shat_update_mono (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint d β)) (q : Fin d → ℝ)
    (i : Fin d) {k k' : ℝ} (hk : Real.cos k' ≤ Real.cos k) :
    shat d β (Function.update q i k') ≤ shat d β (Function.update q i k) := by
  obtain ⟨f, hf, h⟩ := shat_axis hβ hS q i
  rw [h, h]
  exact cosSum_anti hf.summable hf.hankel hf.hankel_succ hk

/-- `(1 - cos k) shat` increases as `cos k` decreases, in one coordinate. -/
theorem shat_mul_mono (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint d β)) (q : Fin d → ℝ)
    (i : Fin d) {k k' : ℝ} (hk : Real.cos k' ≤ Real.cos k) :
    (1 - Real.cos k) * shat d β (Function.update q i k) ≤
      (1 - Real.cos k') * shat d β (Function.update q i k') := by
  obtain ⟨f, hf, h⟩ := shat_axis hβ hS q i
  rw [h, h]
  exact cosSum_mul_mono hf.summable hf.hankel hf.hankel_succ hk

/-- **Monotonicity**: `shat` increases in every `cos (q i)`. -/
theorem shat_mono (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint d β)) {p q : Fin d → ℝ}
    (h : ∀ i, Real.cos (q i) ≤ Real.cos (p i)) : shat d β q ≤ shat d β p := by
  classical
  let z : Finset (Fin d) → Fin d → ℝ := fun s k => if k ∈ s then q k else p k
  have key : ∀ s : Finset (Fin d), shat d β (z s) ≤ shat d β p := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | insert i s hi ih =>
      refine le_trans ?_ ih
      have h1 : z (insert i s) = Function.update (z s) i (q i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [z]
        · simp [z, hk]
      have h2 : z s = Function.update (z s) i (p i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [z, hi]
        · simp [hk]
      rw [h1]
      conv_rhs => rw [h2]
      exact shat_update_mono hβ hS _ i (h i)
  simpa [z] using key univ

/-! ### Diagonal planes -/

/-- The even part of a cosine series. -/
lemma cosSum_add_alternating {f : ℕ → ℝ} (hf : Summable f) (τ : ℝ) :
    cosSum f τ + cosSum (fun n => (-1) ^ n * f n) τ = 2 * cosSum (fun m => f (2 * m)) (2 * τ) := by
  have hf1 : Summable fun n : ℕ => f (n + 1) * Real.cos ((n + 1) * τ) :=
    summable_phase ((summable_nat_add_iff 1).mpr hf) _
  have hf2 : Summable fun n : ℕ => (-1) ^ (n + 1) * f (n + 1) * Real.cos ((n + 1) * τ) := by
    refine summable_phase (Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hf).norm
      fun n => ?_) _
    simp
  set F : ℕ → ℝ := fun n => f (n + 1) * Real.cos ((n + 1) * τ) +
    (-1) ^ (n + 1) * f (n + 1) * Real.cos ((n + 1) * τ) with hF
  have hFs : Summable F := hf1.add hf2
  have he : ∀ k, F (2 * k) = 0 := fun k => by
    simp only [hF, pow_succ, pow_mul]; simp
  have ho : ∀ k : ℕ, F (2 * k + 1) = 2 * (f (2 * (k + 1)) * Real.cos ((k + 1) * (2 * τ))) :=
    fun k => by
      have e : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; simp
      simp only [hF, e]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
      push_cast
      rw [show (2 * (k : ℝ) + 1 + 1) * τ = (k + 1) * (2 * τ) by ring]
      ring
  have hsplit := tsum_even_add_odd (f := F)
    (hFs.comp_injective fun a b h => by simpa using h)
    (hFs.comp_injective fun a b h => by simpa using h)
  simp_rw [he, ho, tsum_zero, tsum_mul_left, zero_add] at hsplit
  have hadd : ∑' n, F n = _ := hf1.tsum_add hf2
  unfold cosSum
  rw [hadd] at hsplit
  simp only [pow_zero, one_mul, mul_zero]
  linarith

/-- The layer sums for the planes `x_0 - x_{j+1} = n`. -/
noncomputable def diagSum (β : ℝ) (j : Fin D) (q : Fin (D + 1) → ℝ) : ℕ → ℝ :=
  layerSum (fun n : ℕ => layerG D β (fun v => v j) n) (Fin.tail q + Pi.single j (q 0))
    ((q 0 + q j.succ) / 2)

lemma dotZ_diag (j : Fin D) (q : Fin (D + 1) → ℝ) (v : Fin D → ℤ) :
    dotZ (Fin.tail q + Pi.single j (q 0)) v = dotZ (Fin.tail q) v + q 0 * v j := by
  simp [dotZ, add_mul, sum_add_distrib, Pi.single_apply, ite_mul]

lemma two_mul_diag (j : Fin D) (q : Fin (D + 1) → ℝ) :
    2 * ((q 0 + q j.succ) / 2) = dotZ (Fin.tail q + Pi.single j (q 0)) (Pi.single j 1) := by
  rw [dotZ_diag]
  simp [dotZ, Pi.single_apply, Fin.tail]
  ring

lemma summable_diagSum (hS : Summable (freePhysTwoPoint (D + 1) β)) (j : Fin D)
    (q : Fin (D + 1) → ℝ) : Summable (diagSum β j q) :=
  summable_layerSum (summable_layerG (fun v => v j) hS)

lemma shat_eq_diagSum (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint (D + 1) β)) (j : Fin D)
    (q : Fin (D + 1) → ℝ) :
    shat (D + 1) β q = cosSum (diagSum β j q) ((q 0 - q j.succ) / 2) := by
  rw [diagSum, ← tsum_layers (b := Pi.single j 1) (summable_layerG (fun v => v j) hS)
    (fun n v => ?_) (two_mul_diag j q), shat_eq_tsum_layers (fun v => v j) hS]
  · refine tsum_congr fun n => tsum_congr fun v => ?_
    rw [dotZ_diag]
    congr 2
    ring
  · rw [layerG, layerG, ← freePhysTwoPoint_comp_swap hβ _ 0 j.succ]
    congr 1
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · simp [add_comm]
    · by_cases hl : l = j
      · subst hl; simp
      · have h1 : l.succ ≠ j.succ := fun h => hl (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l) h1]
        simp [hl]

/-- The momentum `q + π (e_0 + e_{j+1})`. -/
noncomputable def piShift (j : Fin D) (q : Fin (D + 1) → ℝ) : Fin (D + 1) → ℝ :=
  q + Pi.single 0 Real.pi + Pi.single j.succ Real.pi

lemma piShift_zero (j : Fin D) (q : Fin (D + 1) → ℝ) : piShift j q 0 = q 0 + Real.pi := by
  simp [piShift, (Fin.succ_ne_zero j).symm]

lemma piShift_succ (j : Fin D) (q : Fin (D + 1) → ℝ) :
    piShift j q j.succ = q j.succ + Real.pi := by
  simp [piShift, Fin.succ_ne_zero j]

lemma piShift_of_ne {j : Fin D} (q : Fin (D + 1) → ℝ) {i : Fin (D + 1)} (h0 : i ≠ 0)
    (h1 : i ≠ j.succ) : piShift j q i = q i := by
  simp [piShift, h0, h1]

/-- Shifting both coordinates by `π` alternates the layer sums. -/
lemma diagSum_shift (j : Fin D) (q : Fin (D + 1) → ℝ) :
    diagSum β j (piShift j q) =
      fun n => (-1) ^ n * diagSum β j q n := by
  funext n
  simp only [diagSum, layerSum]
  rw [← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have h2 : dotZ (Fin.tail (piShift j q)) v =
      dotZ (Fin.tail q) v + Real.pi * v j := by
    simp [dotZ, piShift, Fin.tail, add_mul, sum_add_distrib, Pi.single_apply, ite_mul,
      Fin.succ_ne_zero]
  rw [dotZ_diag, dotZ_diag, piShift_zero, piShift_succ, h2]
  have h3 : dotZ (Fin.tail q) v + Real.pi * v j + (q 0 + Real.pi) * v j +
      n * ((q 0 + Real.pi + (q j.succ + Real.pi)) / 2) =
      dotZ (Fin.tail q) v + q 0 * v j + n * ((q 0 + q j.succ) / 2) + n * Real.pi +
        (v j : ℤ) * (2 * Real.pi) := by ring
  rw [h3, Real.cos_add_int_mul_two_pi, Real.cos_add_nat_mul_pi]
  ring

lemma admissible_diagSum_even (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint (D + 1) β))
    (j : Fin D) (q : Fin (D + 1) → ℝ) : CosAdmissible fun m => diagSum β j q (2 * m) := by
  have hlay : ∀ n : ℤ, Summable (layerG D β (fun v => v j) n) := fun n =>
    (summable_layerG (fun v => v j) hS).prod_factor n
  refine ⟨(summable_diagSum hS j q).comp_injective fun a b h => by simpa using h,
    fun M c => ?_, fun M c => ?_⟩
  · have h := hankel_layerSum (a := fun i => 2 * i) (fun n => hlay n)
      (layerRP_diag hβ j fun i => 2 * i) (two_mul_diag j q) M c
    simpa only [diagSum, mul_add] using h
  · have h := hankel_layerSum (a := fun i => 2 * i + 1) (fun n => hlay n)
      (layerRP_diag hβ j fun i => 2 * i + 1) (two_mul_diag j q) M c
    refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
    rw [diagSum, show 2 * i + 1 + (2 * k + 1) = 2 * (i + k + 1) by ring]

/-- `shat q + shat (q + π (e_0 + e_{j+1}))` is a cosine series in `q 0 - q (j + 1)`. -/
lemma shat_add_shift (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint (D + 1) β)) (j : Fin D)
    (q : Fin (D + 1) → ℝ) :
    shat (D + 1) β q + shat (D + 1) β (piShift j q) =
      2 * cosSum (fun m => diagSum β j q (2 * m)) (q 0 - q j.succ) := by
  rw [shat_eq_diagSum hβ hS j q, shat_eq_diagSum hβ hS j (piShift j q), diagSum_shift]
  rw [piShift_zero, piShift_succ, add_sub_add_right_eq_sub,
    cosSum_add_alternating (summable_diagSum hS j q)]
  congr 2
  ring

/-- **Splitting a momentum between two axes** costs at most a factor `2`. -/
theorem shat_half (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint (D + 1) β)) (j : Fin D)
    {p q : Fin (D + 1) → ℝ} (hq : q j.succ = 0) (ha : |q 0| ≤ Real.pi) (hp0 : p 0 = q 0 / 2)
    (hpj : p j.succ = q 0 / 2) (hp : ∀ i, i ≠ 0 → i ≠ j.succ → p i = q i) :
    shat (D + 1) β q ≤ 2 * shat (D + 1) β p := by
  have hD : diagSum β j p = diagSum β j q := by
    have h1 : Fin.tail p + Pi.single j (p 0) = Fin.tail q + Pi.single j (q 0) := by
      funext l
      by_cases hl : l = j
      · subst hl; simp [Fin.tail, hq, hp0, hpj]
      · simp [Fin.tail, hl, hp l.succ (Fin.succ_ne_zero l)
          fun h => hl (Fin.succ_injective _ h)]
    unfold diagSum
    rw [h1, hp0, hpj, hq]
    congr 1; ring
  have hadm := admissible_diagSum_even hβ hS j q
  have h1 := shat_add_shift hβ hS j q
  have h2 := shat_add_shift hβ hS j p
  rw [hD, hp0, hpj, sub_self] at h2
  have h3 := cosSum_anti hadm.summable hadm.hankel hadm.hankel_succ
    (k := 0) (k' := q 0 - q j.succ) (by rw [Real.cos_zero]; exact Real.cos_le_one _)
  have h4 := shat_nonneg hβ (Nat.succ_pos D) hS
    (piShift j q)
  have hc : 0 ≤ Real.cos (q 0 / 2) := by
    have := abs_le.mp ha
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h5 : shat (D + 1) β (piShift j p) ≤
      shat (D + 1) β p := by
    refine shat_mono hβ hS fun i => ?_
    by_cases hi0 : i = 0
    · subst hi0
      rw [piShift_zero, hp0, Real.cos_add_pi]; linarith
    · by_cases hij : i = j.succ
      · subst hij
        rw [piShift_succ, hpj, Real.cos_add_pi]; linarith
      · rw [piShift_of_ne p hi0 hij]
  linarith

/-- **From an axis to the main diagonal**: `shat (a e_i) ≤ 2 ^ D shat ((a / 2 ^ D) (1, …, 1))`. -/
theorem shat_axis_le (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint (D + 1) β)) {a : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ Real.pi) (i : Fin (D + 1)) :
    shat (D + 1) β (Pi.single i a) ≤ 2 ^ D * shat (D + 1) β fun _ => a / 2 ^ D := by
  let w : ℕ → Fin (D + 1) → ℝ := fun s k => if k.val ≤ s then a / 2 ^ s else 0
  have key : ∀ s, s ≤ D → shat (D + 1) β (w 0) ≤ 2 ^ s * shat (D + 1) β (w s) := fun s => by
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      let j : Fin D := ⟨s, hs⟩
      have hle : a / 2 ^ s ≤ a := div_le_self ha0 (one_le_pow₀ one_le_two)
      have h0 : 0 ≤ a / 2 ^ s := by positivity
      have hhalf : a / 2 ^ s / 2 = a / 2 ^ (s + 1) := by rw [pow_succ]; field_simp
      let p : Fin (D + 1) → ℝ := fun k =>
        if k = 0 ∨ k = j.succ then a / 2 ^ (s + 1) else w s k
      have hj : (j.succ : Fin (D + 1)).val = s + 1 := rfl
      have h1 : shat (D + 1) β (w s) ≤ 2 * shat (D + 1) β p := by
        refine shat_half hβ hS j ?_ ?_ ?_ ?_ ?_
        · simp only [w, hj]; simp
        · simp only [w, Fin.val_zero, zero_le, ite_true, abs_of_nonneg h0]; linarith
        · simp [p, w, hhalf]
        · simp [p, w, hhalf]
        · intro i h0 hi; simp [p, h0, hi]
      have h2 : shat (D + 1) β p ≤ shat (D + 1) β (w (s + 1)) := by
        refine shat_mono hβ hS fun k => ?_
        by_cases hk : k = 0 ∨ k = j.succ
        · have : k.val ≤ s + 1 := by
            rcases hk with rfl | rfl
            · simp
            · exact hj.le
          simp [p, w, hk, this]
        · have hkj : k.val ≠ s + 1 := fun h => hk (Or.inr (Fin.ext (h.trans hj.symm)))
          by_cases hks : k.val ≤ s
          · have : k.val ≤ s + 1 := by omega
            simp only [p, w, hk, hks, this, ite_true, ite_false]
            refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (hle.trans ha) ?_
            rw [← hhalf]; linarith
          · have : ¬ k.val ≤ s + 1 := by omega
            simp [p, w, hk, hks, this]
      calc shat (D + 1) β (w 0) ≤ 2 ^ s * shat (D + 1) β (w s) := ih (by omega)
        _ ≤ 2 ^ s * (2 * shat (D + 1) β (w (s + 1))) := by gcongr; linarith
        _ = 2 ^ (s + 1) * shat (D + 1) β (w (s + 1)) := by ring
  have hw0 : shat (D + 1) β (Pi.single i a) = shat (D + 1) β (w 0) := by
    rw [← shat_comp_swap hβ (w 0) 0 i]
    congr 1
    funext k
    simp only [w, Nat.le_zero, Fin.val_eq_zero_iff, pow_zero, div_one, Pi.single_apply]
    by_cases hk : k = i
    · subst hk; simp
    · have : Equiv.swap 0 i k ≠ 0 := fun h => hk (by
        have := congrArg (Equiv.swap 0 i) h
        simpa using this)
      simp [hk, this]
  have hwD : w D = fun _ => a / 2 ^ D := by
    funext k; simp [w, Nat.lt_succ_iff.mp k.isLt]
  rw [hw0, ← hwD]
  exact key D le_rfl

end StatMech.Ising.Infrared.SlidingScale
