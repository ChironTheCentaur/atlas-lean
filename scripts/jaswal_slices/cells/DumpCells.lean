import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.SLICE.CellTab
import CELLSMOD

/-! Dump (not part of the library; SLICE / CELLSMOD / CELLSNS / TNAME substituted by the driver):
for every chart of a piece's cell table and every cell of it, the pieces `CellTab.kpieces` with the
shape data of `evalFEx1` and their Bernstein digits, and the cosines `chartXC` as `QE`, in the
format of `scripts/jaswal_t2a_cut/DumpCell.lean` (read by `gen_cellfex.py`). -/

open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx PackedBernstein.Hom
open D4Packing.CasePairs.T2a.FastFEx D4Packing.CasePairs.T2a.FExCut D4Packing.CasePairs.T2a.FastHom
open D4Packing.CasePairs.T2f.CellCharts D4Packing.CasePairs.T2f.SLICE

def PP : List ℕ := CellTab.P
def I2 : ℕ := 2

partial def pre : QE → List String → List String
  | .q r, acc => s!"Q {r.num} {r.den}" :: acc
  | .v i, acc => s!"V {i}" :: acc
  | .add a b, acc => "A" :: pre a (pre b acc)
  | .mul a b, acc => "M" :: pre a (pre b acc)

def ex (e : QE) : String := " ".intercalate (pre e [])

def main : IO Unit := do
  let out ← IO.getEnv "DUMP_OUT"
  let only ← IO.getEnv "DUMP_ONLY"
  let h ← IO.FS.Handle.mk (out.getD "/tmp/dump.tsv") .write
  h.putStrLn s!"P\t{PP}"
  let t := Tab.TNAME
  let b := CELLSNS.bq
  let w := CELLSNS.wq
  let n := CELLSNS.rowsQ.length
  h.putStrLn s!"T\t{t.1.val}{t.2.1.val}{t.2.2.val}\t{CellTab.L t}"
  for (q, qi) in CELLSNS.tab.zipIdx do
    let J := q.capJ n
    for (cl, k) in q.cells.zipIdx do
      let cid := s!"e{qi}_c{k}"
      if only.isNone || only == some cid then
        let ps := CellTab.kpieces t b w J cl
        h.putStrLn s!"{cid}\tOK\t0\t{CellTab.fOK t b w J cl}"
        for (j, e) in (List.range ps.length).zip ps do
          let A := evalFEx1 PP I2 e
          let (ks, d0, d1, d2) := (A.ks, A.d0, A.d1, A.d2)
          let lf := lift1 PP A ks d0 d1 d2
          let Fb := lf.toNat.log2 + 2
          let fm1 := Fb - 1
          let N := (d0 + 1) * (d1 + 1) * (d2 + 1)
          let s2 := Fb
          let s1 := Fb * (d2 + 1)
          let s0 := Fb * ((d1 + 1) * (d2 + 1))
          let R := evalFExS PP I2 s0 s1 s2 e
          let V := liftS PP s0 s1 s2 R ks d0 d1 d2
          let Q := (V + intShl (repFast N Fb : ℤ) fm1).toNat
          let ds := digsFast Fb 16 N Q
          let fs := fac3Fast d0 d1 d2
          let vs := (ds.zip fs).map fun (d, f) => toString ((f : ℤ) * (d : ℤ) - (f : ℤ) * ((2 ^ fm1 : ℕ) : ℤ))
          h.putStrLn s!"{cid}\tshape\t{j}\t{ks} {d0} {d1} {d2} {Fb} {kf PP ks} {N} {ds.length}"
          h.putStrLn s!"{cid}\tbern\t{j}\t{" ".intercalate vs}"
        for e in [0, 1, 2] do
          h.putStrLn s!"{cid}\tX\t{e}\t{ex (chartXC b w J cl (e : Fin 3))}"
        h.flush
  h.putStrLn s!"END"
  h.flush
