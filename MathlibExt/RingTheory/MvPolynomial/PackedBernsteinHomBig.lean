/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinHom

/-!
# `bindH` for tensors past the kernel's numeral cap

The kernel refuses to evaluate `Nat.pow` when the result would have more than `2 ^ 24` bits
(`LEAN_NAT_MAX_SIZE`). `bindH` computes `rep c.N F = (2 ^ (F · N) − 1) / (2 ^ F − 1)` and splits
the Kronecker value with `2 ^ (F · ⌊N / 2⌋)`; for a `26³` chart at `F ≈ 1,290` bits, `F · N` is
about `2.3 · 10⁷`, over the cap. `Nat.shiftLeft` has no such cap, so `bindHS` is `bindH` with every
power of two written as `1 <<< e`, and `bindHS_eq` says the two are equal as functions: a module
proves `bindHS … = true` by `decide +kernel` and hands `bindH_of_S` of it to `sound_pieces`.
-/

@[expose] public section

namespace PackedBernstein.Hom

open PackedBernstein

/-- `2 ^ e` as a shift. -/
def p2 (e : ℕ) : ℕ := 1 <<< e

theorem p2_eq (e : ℕ) : p2 e = 2 ^ e := by simp [p2, Nat.shiftLeft_eq]

/-- `rep n w` with shifts. -/
def repS (n w : ℕ) : ℕ := (p2 (w * n) - 1) / (p2 w - 1)

theorem repS_eq (n w : ℕ) : repS n w = rep n w := by simp [repS, rep, p2_eq]

/-- `digs` with shifts. -/
def digsS (F : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, n, Q => (List.range n).map (dig F Q)
  | d + 1, n, Q => if n ≤ 1 then (List.range n).map (dig F Q) else
      digsS F d (n / 2) (Q % p2 (F * (n / 2))) ++ digsS F d (n - n / 2) (Q / p2 (F * (n / 2)))

theorem digsS_eq (F : ℕ) : ∀ d n Q, digsS F d n Q = digs F d n Q
  | 0, _, _ => rfl
  | d + 1, n, Q => by
    rw [digsS, digs, p2_eq, digsS_eq F d, digsS_eq F d]

/-- **`bindH` with shifts.** Equal to `bindH` (`bindHS_eq`), but every power of two that can be
large is a shift, so the kernel evaluates it at any size. -/
def bindHS (c : Cfg) (P : List ℕ) (e : Ex) (ks : List ℕ) (F kp x : ℕ) : Bool :=
  let A := hv P 1 1 1 e.abs
  decide (0 < F) && zle A.ks ks && Nat.ble A.d0 (c.n0 - 1) && Nat.ble A.d1 (c.n1 - 1) &&
    Nat.ble A.d2 (c.n2 - 1) &&
    decide (lift P 1 1 1 A ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) < ((2 ^ (F - 1) : ℕ) : ℤ)) &&
    (let b2 : ℤ := ((p2 F : ℕ) : ℤ)
     let b1 : ℤ := ((p2 (F * c.n2) : ℕ) : ℤ)
     let b0 : ℤ := ((p2 (F * (c.n1 * c.n2)) : ℕ) : ℤ)
     let V := lift P b0 b1 b2 (hv P b0 b1 b2 e) ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1)
     let Q := (V + ((2 ^ (F - 1) : ℕ) : ℤ) * (repS c.N F : ℤ)).toNat
     (((digsS F 16 c.N Q).zip (digsS c.W 16 c.N x)).zip
        (fac3 (c.n0 - 1) (c.n1 - 1) (c.n2 - 1))).all fun p =>
       Nat.ble (p.1.2 * 2 ^ kp + p.2 * 2 ^ (F - 1)) (p.2 * p.1.1 + c.O * 2 ^ kp))

theorem bindHS_eq (c : Cfg) (P : List ℕ) (e : Ex) (ks : List ℕ) (F kp x : ℕ) :
    bindHS c P e ks F kp x = bindH c P e ks F kp x := by
  simp only [bindHS, bindH, p2_eq, repS_eq, digsS_eq]

theorem bindH_of_S {c : Cfg} {P : List ℕ} {e : Ex} {ks : List ℕ} {F kp x : ℕ}
    (h : bindHS c P e ks F kp x = true) : bindH c P e ks F kp x = true :=
  (bindHS_eq c P e ks F kp x) ▸ h

end PackedBernstein.Hom
