/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No exotic units in the integral group ring of `C₂ × C₂ × C₂ × C₆` (Higman 1940)

We prove that every unit of `ℤ[C₂ × C₂ × C₂ × C₆]` is trivial (of the form `±g`), refuting the
existence of exotic units (`OWR-11129-005`). This is an instance of Higman's theorem (1940) for
finite abelian groups of exponent dividing `6`.

The proof works completely over `ℤ` using the Eisenstein integer ring `ℤ[ζ₆]` (`ζ₆² = ζ₆ - 1`,
`ζ₆⁶ = 1`):
- Every character `χ_k : C₂³ × C₆ → ℤ[ζ₆]ˣ` extends to a ring homomorphism `ev_k : ℤ[G] → ℤ[ζ₆]`.
- Character orthogonality yields the integer Parseval identity
  `∑_k N(ev_k(f)) = 48 ∑_g f(g)²`.
- For a unit `u ∈ ℤ[G]ˣ`, each `ev_k(u)` is a unit in `ℤ[ζ₆]`, so `N(ev_k(u)) = 1`, giving
  `∑_g u(g)² = 1`, hence `u = ±g₀` for a unique `g₀ ∈ G`.
-/

namespace MathlibExt.Algebra.HigmanExoticUnits

/-- Eisenstein integers `a + b ζ₆` where `ζ₆² = ζ₆ - 1` and `ζ₆⁶ = 1`. -/
private structure Eisen where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Eisen

@[ext]
private lemma ext {x y : Eisen} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

private instance : Zero Eisen := ⟨⟨0, 0⟩⟩
private instance : One Eisen := ⟨⟨1, 0⟩⟩
private instance : Add Eisen := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg Eisen := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Sub Eisen := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Mul Eisen :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
private instance : NatCast Eisen := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
private instance : IntCast Eisen := ⟨fun n => ⟨n, 0⟩⟩
private instance : SMul ℕ Eisen := ⟨fun n x => ⟨(n : ℤ) * x.a, (n : ℤ) * x.b⟩⟩
private instance : SMul ℤ Eisen := ⟨fun n x => ⟨n * x.a, n * x.b⟩⟩

private lemma zero_a : (0 : Eisen).a = 0 := rfl
private lemma zero_b : (0 : Eisen).b = 0 := rfl
private lemma one_a : (1 : Eisen).a = 1 := rfl
private lemma one_b : (1 : Eisen).b = 0 := rfl
private lemma add_a (x y : Eisen) : (x + y).a = x.a + y.a := rfl
private lemma add_b (x y : Eisen) : (x + y).b = x.b + y.b := rfl
private lemma neg_a (x : Eisen) : (-x).a = -x.a := rfl
private lemma neg_b (x : Eisen) : (-x).b = -x.b := rfl
private lemma sub_a (x y : Eisen) : (x - y).a = x.a - y.a := rfl
private lemma sub_b (x y : Eisen) : (x - y).b = x.b - y.b := rfl
private lemma mul_a (x y : Eisen) : (x * y).a = x.a * y.a - x.b * y.b := rfl
private lemma mul_b (x y : Eisen) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
private lemma natCast_a (n : ℕ) : (n : Eisen).a = (n : ℤ) := rfl
private lemma natCast_b (n : ℕ) : (n : Eisen).b = 0 := rfl
private lemma intCast_a (n : ℤ) : (n : Eisen).a = n := rfl
private lemma intCast_b (n : ℤ) : (n : Eisen).b = 0 := rfl
private lemma nsmul_a (n : ℕ) (x : Eisen) : (n • x).a = (n : ℤ) * x.a := rfl
private lemma nsmul_b (n : ℕ) (x : Eisen) : (n • x).b = (n : ℤ) * x.b := rfl
private lemma zsmul_a (n : ℤ) (x : Eisen) : (n • x).a = n * x.a := rfl
private lemma zsmul_b (n : ℤ) (x : Eisen) : (n • x).b = n * x.b := rfl

private instance : CommRing Eisen where
  add_assoc x y z := by ext <;> simp only [add_a, add_b] <;> ring
  zero_add x := by ext <;> simp only [add_a, add_b, zero_a, zero_b] <;> ring
  add_zero x := by ext <;> simp only [add_a, add_b, zero_a, zero_b] <;> ring
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp only [nsmul_a, nsmul_b, zero_a, zero_b, Nat.cast_zero, zero_mul]
  nsmul_succ n x := by
    ext <;> simp only [nsmul_a, nsmul_b, add_a, add_b, Nat.cast_add, Nat.cast_one] <;> ring
  add_comm x y := by ext <;> simp only [add_a, add_b] <;> ring
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp only [zsmul_a, zsmul_b, zero_a, zero_b, zero_mul]
  zsmul_succ' n x := by
    ext <;> simp only [zsmul_a, zsmul_b, add_a, add_b, Nat.cast_succ] <;> ring
  zsmul_neg' n x := by
    ext <;> simp only [zsmul_a, zsmul_b, neg_a, neg_b, Int.negSucc_eq, Nat.cast_succ] <;> ring
  neg_add_cancel x := by ext <;> simp only [add_a, add_b, neg_a, neg_b, zero_a, zero_b] <;> ring
  sub_eq_add_neg x y := by ext <;> simp only [sub_a, sub_b, add_a, add_b, neg_a, neg_b] <;> ring
  left_distrib x y z := by ext <;> simp only [mul_a, mul_b, add_a, add_b] <;> ring
  right_distrib x y z := by ext <;> simp only [mul_a, mul_b, add_a, add_b] <;> ring
  zero_mul x := by ext <;> simp only [mul_a, mul_b, zero_a, zero_b] <;> ring
  mul_zero x := by ext <;> simp only [mul_a, mul_b, zero_a, zero_b] <;> ring
  mul_assoc x y z := by ext <;> simp only [mul_a, mul_b] <;> ring
  one_mul x := by ext <;> simp only [mul_a, mul_b, one_a, one_b] <;> ring
  mul_one x := by ext <;> simp only [mul_a, mul_b, one_a, one_b] <;> ring
  mul_comm x y := by ext <;> simp only [mul_a, mul_b] <;> ring
  natCast := Nat.cast
  natCast_zero := rfl
  natCast_succ n := by
    ext
    · simp only [natCast_a, add_a, one_a, Nat.cast_add, Nat.cast_one]
    · simp only [natCast_b, add_b, one_b, add_zero]
  intCast := Int.cast
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    ext
    · simp only [intCast_a, neg_a, natCast_a, Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
    · simp only [intCast_b, neg_b, natCast_b, neg_zero]

private def conj (x : Eisen) : Eisen := ⟨x.a + x.b, -x.b⟩

private def norm (x : Eisen) : ℤ := x.a ^ 2 + x.a * x.b + x.b ^ 2

private lemma conj_zero : conj 0 = 0 := rfl
private lemma conj_add (x y : Eisen) : conj (x + y) = conj x + conj y := by
  ext <;> simp only [conj, add_a, add_b] <;> ring
private lemma conj_mul (x y : Eisen) : conj (x * y) = conj x * conj y := by
  ext <;> simp only [conj, mul_a, mul_b] <;> ring
private lemma conj_intCast (n : ℤ) : conj (n : Eisen) = (n : Eisen) := by
  ext <;> simp only [conj, intCast_a, intCast_b] <;> ring

private lemma conj_sum {ι : Type*} (s : Finset ι) (f : ι → Eisen) :
    conj (∑ i ∈ s, f i) = ∑ i ∈ s, conj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conj_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, conj_add, ih]

private lemma mul_conj (x : Eisen) : x * conj x = ⟨norm x, 0⟩ := by
  ext <;> simp only [conj, norm, mul_a, mul_b] <;> ring

private lemma norm_one : norm 1 = 1 := rfl

private lemma norm_mul (x y : Eisen) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b]; ring

private lemma norm_nonneg (x : Eisen) : 0 ≤ norm x := by
  have h4 : 4 * norm x = (2 * x.a + x.b) ^ 2 + 3 * x.b ^ 2 := by
    simp only [norm]; ring
  nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]

private lemma norm_eq_one_of_mul_eq_one {x y : Eisen} (h : x * y = 1) : norm x = 1 := by
  have hmul : norm x * norm y = 1 := by rw [← norm_mul, h, norm_one]
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hy1 : 1 ≤ norm y := by
    by_contra h0
    have hy0 : norm y = 0 := by omega
    rw [hy0, mul_zero] at hmul
    omega
  nlinarith

private lemma sum_a {ι : Type*} (s : Finset ι) (f : ι → Eisen) :
    (∑ i ∈ s, f i).a = ∑ i ∈ s, (f i).a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_a]
  | insert a s ha ih => simp [Finset.sum_insert ha, add_a, ih]

private def zeta : Eisen := ⟨0, 1⟩

private lemma zeta_pow_six : zeta ^ 6 = 1 := by decide

private lemma zeta_pow_mod_six (n : ℕ) : zeta ^ (n % 6) = zeta ^ n := by
  have hdiv := Nat.div_add_mod n 6
  conv_rhs => rw [← hdiv, pow_add, pow_mul, zeta_pow_six, one_pow, one_mul]

end Eisen

private abbrev GroupG : Type := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 6

private def chi2 (k x : ZMod 2) : Eisen :=
  if (k * x).val = 0 then 1 else -1

private lemma chi2_zero (k : ZMod 2) : chi2 k 0 = 1 := by
  fin_cases k <;> decide

private lemma chi2_add (k x y : ZMod 2) : chi2 k (x + y) = chi2 k x * chi2 k y := by
  fin_cases k <;> fin_cases x <;> fin_cases y <;> decide

private lemma conj_chi2 (k x : ZMod 2) : Eisen.conj (chi2 k x) = chi2 k (-x) := by
  fin_cases k <;> fin_cases x <;> decide

private lemma sum_chi2 (x : ZMod 2) : ∑ k : ZMod 2, chi2 k x = if x = 0 then 2 else 0 := by
  fin_cases x <;> decide

private def chi6 (k x : ZMod 6) : Eisen :=
  Eisen.zeta ^ (k * x).val

private lemma chi6_zero (k : ZMod 6) : chi6 k 0 = 1 := by
  simp [chi6]

private lemma chi6_add (k x y : ZMod 6) : chi6 k (x + y) = chi6 k x * chi6 k y := by
  simp only [chi6, mul_add, ZMod.val_add, ← pow_add, Eisen.zeta_pow_mod_six]

private lemma conj_chi6 (k x : ZMod 6) : Eisen.conj (chi6 k x) = chi6 k (-x) := by
  fin_cases k <;> fin_cases x <;> decide

private lemma sum_chi6 (x : ZMod 6) : ∑ k : ZMod 6, chi6 k x = if x = 0 then 6 else 0 := by
  fin_cases x <;> decide

private def chi (k : GroupG) : Multiplicative GroupG →* Eisen where
  toFun g :=
    let x := Multiplicative.toAdd g
    chi2 k.1 x.1 * chi2 k.2.1 x.2.1 * chi2 k.2.2.1 x.2.2.1 * chi6 k.2.2.2 x.2.2.2
  map_one' := by
    simp [chi2_zero, chi6_zero]
  map_mul' g₁ g₂ := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, chi2_add, chi6_add]
    ring

private lemma conj_chi (k x : GroupG) :
    Eisen.conj (chi k (.ofAdd x)) = chi k (.ofAdd (-x)) := by
  simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Eisen.conj_mul, conj_chi2,
    conj_chi6, Prod.fst_neg, Prod.snd_neg]

private lemma sum_chi (d : GroupG) :
    ∑ k : GroupG, chi k (.ofAdd d) = if d = 0 then (48 : Eisen) else 0 := by
  rcases d with ⟨d₁, d₂, d₃, d₄⟩
  have hprod :
      ∑ k : GroupG, chi k (.ofAdd (d₁, d₂, d₃, d₄)) =
        (∑ k₁ : ZMod 2, chi2 k₁ d₁) * ((∑ k₂ : ZMod 2, chi2 k₂ d₂) *
          ((∑ k₃ : ZMod 2, chi2 k₃ d₃) * (∑ k₄ : ZMod 6, chi6 k₄ d₄))) := by
    simp only [Fintype.sum_prod_type, chi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_assoc]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hprod, sum_chi2, sum_chi2, sum_chi2, sum_chi6]
  by_cases h1 : d₁ = 0 <;> by_cases h2 : d₂ = 0 <;> by_cases h3 : d₃ = 0 <;> by_cases h4 : d₄ = 0
  all_goals simp only [h1, h2, h3, h4, ↓reduceIte, Prod.mk_eq_zero, and_self, and_false,
    false_and, mul_zero, zero_mul]
  decide

private noncomputable def ev (k : GroupG) : AddMonoidAlgebra ℤ GroupG →ₐ[ℤ] Eisen :=
  AddMonoidAlgebra.lift ℤ Eisen GroupG (chi k)

private lemma ev_eq_sum (k : GroupG) (f : AddMonoidAlgebra ℤ GroupG) :
    ev k f = ∑ g : GroupG, (f.coeff g : Eisen) * chi k (.ofAdd g) := by
  rw [ev, AddMonoidAlgebra.lift_apply']
  rw [Finsupp.sum_fintype]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rfl
  · intro g; rw [map_zero, zero_mul]

private lemma parseval (f : AddMonoidAlgebra ℤ GroupG) :
    ∑ k : GroupG, Eisen.norm (ev k f) = 48 * ∑ g : GroupG, (f.coeff g) ^ 2 := by
  have hmain :
      ∑ k : GroupG, ev k f * Eisen.conj (ev k f) =
        ∑ g : GroupG, ((48 * (f.coeff g) ^ 2 : ℤ) : Eisen) := by
    calc
      ∑ k : GroupG, ev k f * Eisen.conj (ev k f)
        = ∑ k : GroupG,
            (∑ g : GroupG, (f.coeff g : Eisen) * chi k (.ofAdd g)) *
              (∑ h : GroupG, (f.coeff h : Eisen) * chi k (.ofAdd (-h))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ev_eq_sum, Eisen.conj_sum]
          congr 1
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Eisen.conj_mul, Eisen.conj_intCast, conj_chi]
      _ = ∑ k : GroupG, ∑ g : GroupG, ∑ h : GroupG,
            ((f.coeff g * f.coeff h : ℤ) : Eisen) * chi k (.ofAdd (g - h)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
          have hmul : chi k (.ofAdd g) * chi k (.ofAdd (-h)) = chi k (.ofAdd (g - h)) := by
            rw [← map_mul, ← ofAdd_add, sub_eq_add_neg]
          rw [Int.cast_mul, ← hmul]
          ring
      _ = ∑ g : GroupG, ∑ h : GroupG,
            ((f.coeff g * f.coeff h : ℤ) : Eisen) * ∑ k : GroupG, chi k (.ofAdd (g - h)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ g : GroupG, ∑ h : GroupG,
            ((f.coeff g * f.coeff h : ℤ) : Eisen) * (if g - h = 0 then (48 : Eisen) else 0) := by
          simp_rw [sum_chi]
      _ = ∑ g : GroupG, ((48 * (f.coeff g) ^ 2 : ℤ) : Eisen) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_eq_single g]
          · simp only [sub_self, ↓reduceIte, sq, Int.cast_mul]
            have h48 : ((48 : ℤ) : Eisen) = (48 : Eisen) := rfl
            rw [h48]; ring
          · intro h _ hne
            have hsub : g - h ≠ 0 := sub_ne_zero.mpr hne.symm
            simp [hsub]
          · intro hg; exact absurd (Finset.mem_univ g) hg
  have ha := congrArg Eisen.a hmain
  simp only [Eisen.sum_a, Eisen.mul_conj, Eisen.intCast_a] at ha
  rw [ha, ← Finset.mul_sum]

@[expose] public section

/-- **No exotic units in `ℤ[C₂ × C₂ × C₂ × C₆]` (Higman 1940; `OWR-11129-005`).**
Every unit `u` of the integral group ring of `C₂ × C₂ × C₂ × C₆` is trivial: `u = s • g` for
some `g ∈ C₂ × C₂ × C₂ × C₆` and `s ∈ {±1}`. -/
public theorem unit_eq_single (u : (AddMonoidAlgebra ℤ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 6))ˣ) :
    ∃ (g : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 6) (s : ℤˣ),
      (↑u : AddMonoidAlgebra ℤ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 6)) =
        AddMonoidAlgebra.single g (↑s : ℤ) := by
  have hnorm : ∀ k : GroupG, Eisen.norm (ev k (↑u : AddMonoidAlgebra ℤ GroupG)) = 1 := fun k => by
    apply Eisen.norm_eq_one_of_mul_eq_one (y := ev k (↑u⁻¹ : AddMonoidAlgebra ℤ GroupG))
    rw [← map_mul, Units.mul_inv, map_one]
  have hcard : (Finset.univ : Finset GroupG).card = 48 := by decide
  have hsum_norm : ∑ k : GroupG, Eisen.norm (ev k (↑u : AddMonoidAlgebra ℤ GroupG)) = 48 := by
    simp [hnorm, hcard]
  have hsq_sum : ∑ g : GroupG, ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g) ^ 2 = 1 := by
    have hp := parseval (↑u : AddMonoidAlgebra ℤ GroupG)
    rw [hsum_norm] at hp
    omega
  have hex : ∃ g₀ : GroupG, (↑u : AddMonoidAlgebra ℤ GroupG).coeff g₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ g : GroupG, ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g) ^ 2 = 0 :=
      Finset.sum_eq_zero fun g _ => by simp [hall g]
    omega
  obtain ⟨g₀, hg₀⟩ := hex
  have hg₀_ge : 1 ≤ ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g₀) ^ 2 := by
    have hpos : 0 < ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g₀) ^ 2 := sq_pos_of_ne_zero hg₀
    omega
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset GroupG))
    (f := fun g => ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g) ^ 2) (Finset.mem_univ g₀)
  have hrest_nonneg :
      0 ≤ ∑ g ∈ Finset.univ.erase g₀, ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g) ^ 2 :=
    Finset.sum_nonneg fun g _ => sq_nonneg _
  have hg₀_sq : ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g₀) ^ 2 = 1 := by omega
  have hrest_zero :
      ∑ g ∈ Finset.univ.erase g₀, ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g) ^ 2 = 0 := by omega
  have hother : ∀ g : GroupG, g ≠ g₀ → (↑u : AddMonoidAlgebra ℤ GroupG).coeff g = 0 := by
    intro g hne
    have hmem : g ∈ Finset.univ.erase g₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ g⟩
    have hle : ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g) ^ 2 ≤
        ∑ x ∈ Finset.univ.erase g₀, ((↑u : AddMonoidAlgebra ℤ GroupG).coeff x) ^ 2 :=
      Finset.single_le_sum (fun x _ => sq_nonneg _) hmem
    have hsq0 : ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g) ^ 2 = 0 := by
      have := sq_nonneg ((↑u : AddMonoidAlgebra ℤ GroupG).coeff g)
      omega
    exact sq_eq_zero_iff.mp hsq0
  have hpm : (↑u : AddMonoidAlgebra ℤ GroupG).coeff g₀ = 1 ∨
      (↑u : AddMonoidAlgebra ℤ GroupG).coeff g₀ = -1 := by
    have h := sq_eq_one_iff.mp hg₀_sq
    exact h
  rcases hpm with h1 | hm1
  · refine ⟨g₀, 1, ?_⟩
    ext g
    by_cases hg : g = g₀
    · subst hg; simp [h1]
    · simp [hother g hg, hg]
  · refine ⟨g₀, -1, ?_⟩
    ext g
    by_cases hg : g = g₀
    · subst hg; simp [hm1]
    · simp [hother g hg, hg]

end

end MathlibExt.Algebra.HigmanExoticUnits
