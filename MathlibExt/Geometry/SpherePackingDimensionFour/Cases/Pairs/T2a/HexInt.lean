/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Term

/-!
# `hexInt%`: a large integer literal written in hexadecimal

A chunk value of a big cell (`FastFEx16Chunk`) is an integer with millions of digits. Its module
states it as `hexInt% "…"`, read in time linear in the digits up to the cost of `Nat`
multiplication (a decimal numeral of that size takes the parser quadratic time). The literal is
not trusted: it is used only through a kernel check that the chunk evaluates to it.
-/

public meta section

open Lean Elab Term Meta

/-- An integer literal as a kernel term. -/
def hexIntExpr : Int → Expr
  | .ofNat n => mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)

/-- The value of the hexadecimal digits `b[lo:hi]` (split in halves: linear in the digits up to the cost of
`Nat` multiplication, where a digit-by-digit fold is quadratic). -/
partial def hexNatOfDigits (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo + 64 then
    (List.range (hi - lo)).foldl (fun acc i =>
      let c := (b.get! (lo + i)).toNat
      acc * 16 + (if c ≤ 57 then c - 48 else if c ≤ 70 then c - 55 else c - 87)) 0
  else
    let mid := lo + (hi - lo) / 2
    (hexNatOfDigits b lo mid <<< (4 * (hi - mid))) + hexNatOfDigits b mid hi

/-- `hexInt% "-1f…"`: the integer written in hexadecimal (optional leading `-`), as a kernel literal.
A chunk value of a big cell has millions of digits; a decimal numeral of that size takes the parser
quadratic time. -/
elab "hexInt% " s:str : term => do
  let b := s.getString.toUTF8
  let neg := b.size > 0 && b.get! 0 == 45
  let lo := if neg then 1 else 0
  let hexd (c : UInt8) : Bool := (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)
  unless b.size > lo && (List.range (b.size - lo)).all (fun i => hexd (b.get! (lo + i))) do
    throwError "hexInt%: not a hexadecimal integer"
  let n := hexNatOfDigits b lo b.size
  return hexIntExpr (if neg then -(n : Int) else (n : Int))
