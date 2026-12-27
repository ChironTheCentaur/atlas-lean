/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Block Bound and Local Mass Bound for Positive-Definite Kernels on `ℤ^d`

Let `h : ℤ^d → ℝ` be nonnegative, even and positive definite, and write
`χ_n = ∑_{‖x‖_∞ ≤ n} h x`. Testing positive definiteness against `1_B - 1_{B + b}` for the cube
`B = [0, 2k)^d` gives the block bound

  `∑_{‖x - b‖_∞ ≤ k} h x ≤ 2^d χ_{2k}`    for every `b ∈ ℤ^d`, `k ≥ 1`.

Covering a large box by such blocks gives the doubling-type bound `χ_{L R} ≤ (4 L + 2)^d χ_R`
(`R ≥ 2`), so the normalised measures `μ_R = χ_R⁻¹ ∑_x h x δ_{x / R}` give the box `[-L, L]^d` mass
at most `(4 L + 2)^d`, uniformly in `R`. That uniform local bound is the tightness input for the
vague compactness of the scaling measures `μ_R`.

This is the `d`-dimensional form of Lemma 2.5 of Qiu (stated there on `ℤ^3` with constant `8`).

## Main results

* `IsPosDefKernel`: `∑_{x, y ∈ s} c x c y h (x - y) ≥ 0` for every finite `s` and real `c`.
* `block_sum_le`: the block bound `∑_{z ∈ symBox d k} h (b + z) ≤ 2^d χ_{2k}`.
* `boxSum_mul_le`: `χ_{L R} ≤ (4 L + 2)^d χ_R` for `R ≥ 2`.
* `boxMass_le`: `χ_{L R} / χ_R ≤ (4 L + 2)^d` whenever `χ_R > 0`.

## References

- Z. Qiu, *Universal rotational invariance of two-point functions in cubic lattice models:
  Ising, Potts and O(N)*, arXiv:2611.35889 (2026), Lemma 2.5 and Proposition 3.1.
-/

@[expose] public section

namespace StatMech.Ising.Scaling

open Finset

variable {d : ℕ}

/-- The symmetric box `{x ∈ ℤ^d : ‖x‖_∞ ≤ n}`. -/
def symBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The half-open cube `[0, m)^d`. -/
def cube (d m : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) m

/-- The box sum `χ_n = ∑_{‖x‖_∞ ≤ n} h x`. -/
noncomputable def boxSum (h : (Fin d → ℤ) → ℝ) (n : ℕ) : ℝ := ∑ x ∈ symBox d n, h x

/-- A kernel `h` on `ℤ^d` is positive definite if every finite quadratic form
`∑_{x, y ∈ s} c x c y h (x - y)` is nonnegative. -/
def IsPosDefKernel (h : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ),
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * h (x - y)

lemma mem_symBox {n : ℕ} {x : Fin d → ℤ} : x ∈ symBox d n ↔ ∀ i, |x i| ≤ n := by
  simp [symBox, Fintype.mem_piFinset, abs_le]

lemma mem_cube {m : ℕ} {x : Fin d → ℤ} : x ∈ cube d m ↔ ∀ i, 0 ≤ x i ∧ x i < m := by
  simp [cube, Fintype.mem_piFinset]

lemma card_cube (d m : ℕ) : (cube d m).card = m ^ d := by
  simp [cube, Fintype.card_piFinset]

lemma symBox_mono {m n : ℕ} (hmn : m ≤ n) : symBox d m ⊆ symBox d n := by
  intro x hx
  rw [mem_symBox] at hx ⊢
  exact fun i => (hx i).trans (by exact_mod_cast hmn)

lemma boxSum_mono {h : (Fin d → ℤ) → ℝ} (h0 : ∀ x, 0 ≤ h x) {m n : ℕ} (hmn : m ≤ n) :
    boxSum h m ≤ boxSum h n :=
  sum_le_sum_of_subset_of_nonneg (symBox_mono hmn) (fun x _ _ => h0 x)

lemma boxSum_nonneg {h : (Fin d → ℤ) → ℝ} (h0 : ∀ x, 0 ≤ h x) (n : ℕ) : 0 ≤ boxSum h n :=
  sum_nonneg fun x _ => h0 x

/-- The quadratic form of the cube against itself is at most `(2k)^d χ_{2k}`. -/
lemma cube_self_le {h : (Fin d → ℤ) → ℝ} (h0 : ∀ x, 0 ≤ h x) (m : ℕ) :
    ∑ u ∈ cube d m, ∑ v ∈ cube d m, h (u - v) ≤ (m : ℝ) ^ d * boxSum h m := by
  have hrow : ∀ u ∈ cube d m, ∑ v ∈ cube d m, h (u - v) ≤ boxSum h m := by
    intro u hu
    have hinj : Set.InjOn (fun v => u - v) (cube d m : Set (Fin d → ℤ)) := by
      intro a _ b _ hab
      simpa using hab
    rw [← sum_image (f := h) (fun a ha b hb hab => hinj ha hb hab)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => h0 x)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    rw [mem_cube] at hu hv
    rw [mem_symBox]
    intro i
    simp only [Pi.sub_apply]
    have := hu i; have := hv i
    rw [abs_le]; constructor <;> omega
  calc ∑ u ∈ cube d m, ∑ v ∈ cube d m, h (u - v)
      ≤ ∑ _u ∈ cube d m, boxSum h m := sum_le_sum hrow
    _ = (m : ℝ) ^ d * boxSum h m := by
        rw [sum_const, card_cube, nsmul_eq_mul]; push_cast; ring

/-- The sign-adapted sub-cube used to place a displacement `z` inside `[0, 2k)^d`. -/
def adaptedCube (k : ℕ) (z : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => if 0 ≤ z i then Finset.Ico (0 : ℤ) k else Finset.Ico (k : ℤ) (2 * k)

lemma card_adaptedCube (k : ℕ) (z : Fin d → ℤ) : (adaptedCube k z).card = k ^ d := by
  rw [adaptedCube, Fintype.card_piFinset]
  have : ∀ i, (if 0 ≤ z i then Finset.Ico (0 : ℤ) k else Finset.Ico (k : ℤ) (2 * k)).card = k := by
    intro i
    split_ifs <;> simp [Int.card_Ico]; omega
  simp [this]

/-- The cross term of the cube and its translate dominates `k^d` copies of the block sum. -/
lemma block_le_cross {h : (Fin d → ℤ) → ℝ} (h0 : ∀ x, 0 ≤ h x) (heven : ∀ x, h (-x) = h x)
    (k : ℕ) (b : Fin d → ℤ) :
    (k : ℝ) ^ d * ∑ z ∈ symBox d k, h (b + z) ≤
      ∑ u ∈ cube d (2 * k), ∑ v ∈ cube d (2 * k), h (u - (v + b)) := by
  classical
  have hL : (k : ℝ) ^ d * ∑ z ∈ symBox d k, h (b + z) =
      ∑ p ∈ (symBox d k).sigma (adaptedCube k), h (p.2 - (p.2 + p.1 + b)) := by
    rw [sum_sigma, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have hc : ∀ u : Fin d → ℤ, h (u - (u + z + b)) = h (b + z) := by
      intro u
      rw [← heven (b + z)]
      congr 1
      abel
    simp only [hc, sum_const, card_adaptedCube, nsmul_eq_mul]
    push_cast; ring
  rw [hL, ← sum_product']
  let e : (Σ _z : Fin d → ℤ, Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ) :=
    fun p => (p.2, p.2 + p.1)
  have hinj : Set.InjOn e ((symBox d k).sigma (adaptedCube k) : Set _) := by
    rintro ⟨z, u⟩ _ ⟨z', u'⟩ _ hzu
    simp only [e, Prod.mk.injEq] at hzu
    obtain ⟨rfl, h2⟩ := hzu
    have : z = z' := by simpa using h2
    subst this; rfl
  have hval : ∀ p ∈ (symBox d k).sigma (adaptedCube k),
      h (p.2 - (p.2 + p.1 + b)) =
        (fun q : (Fin d → ℤ) × (Fin d → ℤ) => h (q.1 - (q.2 + b))) (e p) := by
    intro p _; rfl
  rw [sum_congr rfl hval, ← sum_image (f := fun q : (Fin d → ℤ) × (Fin d → ℤ) =>
    h (q.1 - (q.2 + b))) (fun a ha c hc hac => hinj ha hc hac)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => h0 _)
  intro q hq
  obtain ⟨⟨z, u⟩, hp, rfl⟩ := mem_image.mp hq
  rw [mem_sigma, mem_symBox] at hp
  obtain ⟨hz, hu⟩ := hp
  simp only [adaptedCube, Fintype.mem_piFinset] at hu
  simp only [e]
  dsimp only at hz hu
  rw [mem_product, mem_cube, mem_cube]
  dsimp only
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hui := hu i
    split_ifs at hui <;> simp only [Finset.mem_Ico] at hui <;> constructor <;> omega
  · have hzi := hz i; have hui := hu i
    rw [abs_le] at hzi
    simp only [Pi.add_apply]
    split_ifs at hui with hs <;> simp only [Finset.mem_Ico] at hui <;> constructor <;> omega

/-- The quadratic form of `c = 1_B - 1_{B + b}`, expanded. -/
lemma posDef_cube_translate {h : (Fin d → ℤ) → ℝ} (hpd : IsPosDefKernel h)
    (heven : ∀ x, h (-x) = h x) (m : ℕ) (b : Fin d → ℤ) :
    ∑ u ∈ cube d m, ∑ v ∈ cube d m, h (u - (v + b)) ≤
      ∑ u ∈ cube d m, ∑ v ∈ cube d m, h (u - v) := by
  classical
  set B := cube d m
  set B' := B.image (· + b)
  have hinj : ∀ x ∈ B, ∀ y ∈ B, x + b = y + b → x = y := fun x _ y _ hxy => by simpa using hxy
  set s := B ∪ B'
  let c : (Fin d → ℤ) → ℝ := fun x => (if x ∈ B then 1 else 0) - (if x ∈ B' then 1 else 0)
  have hpos := hpd s c
  -- `∑_{x ∈ s} c x F x = ∑_{B} F - ∑_{B'} F`.
  have hlin : ∀ F : (Fin d → ℤ) → ℝ, ∑ x ∈ s, c x * F x = ∑ x ∈ B, F x - ∑ x ∈ B', F x := by
    intro F
    simp only [c, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
    rw [sum_ite_mem, sum_ite_mem, inter_eq_right.mpr subset_union_left,
      inter_eq_right.mpr subset_union_right]
  have hexp : ∑ x ∈ s, ∑ y ∈ s, c x * c y * h (x - y) =
      ∑ x ∈ B, (∑ y ∈ B, h (x - y) - ∑ y ∈ B', h (x - y)) -
        ∑ x ∈ B', (∑ y ∈ B, h (x - y) - ∑ y ∈ B', h (x - y)) := by
    rw [← hlin]
    refine sum_congr rfl fun x _ => ?_
    rw [← hlin]
    rw [mul_sum]
    refine sum_congr rfl fun y _ => by ring
  have himg : ∀ F : (Fin d → ℤ) → ℝ, ∑ y ∈ B', F y = ∑ y ∈ B, F (y + b) := fun F =>
    sum_image hinj
  rw [hexp] at hpos
  simp only [himg] at hpos
  -- the translated block equals the original one, and the two cross terms agree by evenness
  have htr : ∑ x ∈ B, ∑ y ∈ B, h (x + b - (y + b)) = ∑ x ∈ B, ∑ y ∈ B, h (x - y) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by congr 1; abel
  have hsym : ∑ x ∈ B, ∑ y ∈ B, h (x + b - y) = ∑ x ∈ B, ∑ y ∈ B, h (x - (y + b)) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← heven]; congr 1; abel
  rw [sum_sub_distrib, sum_sub_distrib, htr, hsym] at hpos
  linarith

/-- **Block bound** (Qiu, Lemma 2.5, in `d` dimensions). For a nonnegative, even,
positive-definite kernel on `ℤ^d`, every block of radius `k ≥ 1` carries at most `2^d χ_{2k}`. -/
theorem block_sum_le {h : (Fin d → ℤ) → ℝ} (h0 : ∀ x, 0 ≤ h x) (heven : ∀ x, h (-x) = h x)
    (hpd : IsPosDefKernel h) {k : ℕ} (hk : 1 ≤ k) (b : Fin d → ℤ) :
    ∑ z ∈ symBox d k, h (b + z) ≤ 2 ^ d * boxSum h (2 * k) := by
  have h1 := block_le_cross h0 heven k b
  have h2 := posDef_cube_translate hpd heven (2 * k) b
  have h3 := cube_self_le h0 (2 * k)
  have hkpos : (0 : ℝ) < (k : ℝ) ^ d := by positivity
  have hpow : ((2 * k : ℕ) : ℝ) ^ d = 2 ^ d * (k : ℝ) ^ d := by push_cast; rw [mul_pow]
  rw [hpow] at h3
  have : (k : ℝ) ^ d * ∑ z ∈ symBox d k, h (b + z) ≤ (k : ℝ) ^ d * (2 ^ d * boxSum h (2 * k)) := by
    nlinarith
  exact le_of_mul_le_mul_left this hkpos

/-- Covering: every point of the box of radius `(2k+1) m + k` lies in a block `(2k+1) c + [-k, k]^d`
with `‖c‖_∞ ≤ m`. -/
lemma symBox_subset_cover (k m : ℕ) :
    symBox d ((2 * k + 1) * m + k) ⊆
      ((symBox d m) ×ˢ (symBox d k)).image
        (fun p => (2 * (k : ℤ) + 1) • p.1 + p.2) := by
  intro x hx
  rw [mem_symBox] at hx
  rw [mem_image]
  refine ⟨(fun i => (x i + k) / (2 * k + 1),
    fun i => x i - (2 * k + 1) * ((x i + k) / (2 * k + 1))),
    ?_, ?_⟩
  · rw [mem_product, mem_symBox, mem_symBox]
    have hq : (0 : ℤ) < 2 * k + 1 := by positivity
    have key : ∀ i, (2 * (k : ℤ) + 1) * ((x i + k) / (2 * k + 1)) + (x i + k) % (2 * k + 1)
        = x i + k ∧ 0 ≤ (x i + k) % (2 * k + 1) ∧ (x i + k) % (2 * k + 1) < 2 * k + 1 :=
      fun i => ⟨Int.mul_ediv_add_emod _ _, Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · dsimp only
      obtain ⟨h3, h1, h2⟩ := key i
      have hxi := hx i
      set q := (x i + k) / (2 * k + 1)
      set r := (x i + k) % (2 * k + 1)
      rw [abs_le] at hxi ⊢
      push_cast at hxi
      constructor
      · by_contra hc
        have hq1 : q ≤ -(m : ℤ) - 1 := by omega
        have := mul_le_mul_of_nonneg_left hq1 hq.le
        nlinarith
      · by_contra hc
        have hq1 : (m : ℤ) + 1 ≤ q := by omega
        have := mul_le_mul_of_nonneg_left hq1 hq.le
        nlinarith
    · dsimp only
      obtain ⟨h3, h1, h2⟩ := key i
      rw [abs_le]
      constructor <;> linarith
  · funext i
    simp

/-- **Doubling-type bound.** `χ_{L R} ≤ (4 L + 2)^d χ_R` for every `R ≥ 2` and `L`. -/
theorem boxSum_mul_le {h : (Fin d → ℤ) → ℝ} (h0 : ∀ x, 0 ≤ h x) (heven : ∀ x, h (-x) = h x)
    (hpd : IsPosDefKernel h) {R : ℕ} (hR : 2 ≤ R) (L : ℕ) :
    boxSum h (L * R) ≤ ((4 * L + 2 : ℕ) : ℝ) ^ d * boxSum h R := by
  classical
  set k := R / 2 with hkdef
  have hk : 1 ≤ k := by omega
  have hcover : L * R ≤ (2 * k + 1) * L + k := by
    have : R ≤ 2 * k + 1 := by omega
    calc L * R ≤ L * (2 * k + 1) := Nat.mul_le_mul_left L this
      _ ≤ (2 * k + 1) * L + k := by rw [Nat.mul_comm L]; exact Nat.le_add_right _ _
  have hsub := (symBox_mono (d := d) hcover).trans (symBox_subset_cover k L)
  have hblock : ∀ c : Fin d → ℤ, ∑ z ∈ symBox d k, h ((2 * (k : ℤ) + 1) • c + z) ≤
      2 ^ d * boxSum h R := fun c =>
    (block_sum_le h0 heven hpd hk _).trans
      (mul_le_mul_of_nonneg_left (boxSum_mono h0 (by omega)) (by positivity))
  calc boxSum h (L * R)
      ≤ ∑ x ∈ ((symBox d L) ×ˢ (symBox d k)).image
          (fun p => (2 * (k : ℤ) + 1) • p.1 + p.2), h x :=
        sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => h0 x)
    _ ≤ ∑ p ∈ (symBox d L) ×ˢ (symBox d k), h ((2 * (k : ℤ) + 1) • p.1 + p.2) :=
        sum_image_le_of_nonneg (fun x _ => h0 x)
    _ = ∑ c ∈ symBox d L, ∑ z ∈ symBox d k, h ((2 * (k : ℤ) + 1) • c + z) := sum_product _ _ _
    _ ≤ ∑ _c ∈ symBox d L, 2 ^ d * boxSum h R := sum_le_sum fun c _ => hblock c
    _ = ((2 * L + 1 : ℕ) : ℝ) ^ d * (2 ^ d * boxSum h R) := by
        rw [sum_const, nsmul_eq_mul]
        congr 1
        simp only [symBox, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ,
          Fintype.card_fin]
        have : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
        rw [this]; push_cast; ring
    _ = ((4 * L + 2 : ℕ) : ℝ) ^ d * boxSum h R := by
        rw [← mul_assoc, ← mul_pow]; push_cast; ring_nf

/-- **Uniform local mass bound.** The normalised scaling measure `μ_R` gives the box `[-L, L]^d`
mass `χ_{L R} / χ_R ≤ (4 L + 2)^d`, uniformly in `R ≥ 2`. -/
theorem boxMass_le {h : (Fin d → ℤ) → ℝ} (h0 : ∀ x, 0 ≤ h x) (heven : ∀ x, h (-x) = h x)
    (hpd : IsPosDefKernel h) {R : ℕ} (hR : 2 ≤ R) (hpos : 0 < boxSum h R) (L : ℕ) :
    boxSum h (L * R) / boxSum h R ≤ ((4 * L + 2 : ℕ) : ℝ) ^ d := by
  rw [div_le_iff₀ hpos]
  exact boxSum_mul_le h0 heven hpd hR L

end StatMech.Ising.Scaling
