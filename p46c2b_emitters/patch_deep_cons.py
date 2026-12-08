#!/usr/bin/env python3
"""
Surgical retro-patcher for Lean 4 `maxRecDepth` on deep `check*SpinBoxesFast_cons` chains.

Rewrites any box list (`> thresh` boxes) and its matching `*_ok` theorem into
`<= chunk`-box chunks (`_c0 ++ _c1 ++ ...`) and polymorphic `step_k` lemmas
(`_s0 <| _s1 <| ... <| _last`) without modifying `Bootstrap3DFastKernelCert.lean`,
re-running Python solvers, or touching any individual `decide +kernel` box lemma.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import emit_bi_q2_lean as E

CONS_RE = re.compile(
    r"^  (check(?:Single|Even|Odd)SpinBoxesFast_cons) \(by decide\) \(by decide\) (\w+) <\|$"
)
NIL_RE = re.compile(
    r"^  (check(?:Single|Even|Odd)SpinBoxesFast_nil) \(by decide\)$"
)
BOX_TUPLE_RE = re.compile(r"⟨([^⟩]+)⟩")
IMPORT_CORE_RE = re.compile(
    r"^public import PhyslibExt\.CondensedMatter\.IsingModel\.Criticality\.(\w+Core)$",
    re.M,
)


def parse_deep_theorems(path: Path, thresh: int) -> list[dict]:
    lines = path.read_text(encoding="utf-8").splitlines()
    found = []
    i = 0
    while i < len(lines):
        ln = lines[i]
        if (ln.startswith("theorem ") or ln.startswith("private theorem ")) and ln.endswith(" :"):
            start = i
            j = i + 1
            while j < len(lines) and not CONS_RE.match(lines[j]):
                if lines[j].startswith(("theorem ", "private theorem ", "def ", "private def ", "end ")):
                    break
                j += 1
            if j < len(lines) and CONS_RE.match(lines[j]):
                b_names = []
                cons_name = None
                k = j
                while k < len(lines):
                    m = CONS_RE.match(lines[k])
                    if not m:
                        break
                    cons_name = m.group(1)
                    b_names.append(m.group(2))
                    k += 1
                if k < len(lines) and NIL_RE.match(lines[k]) and len(b_names) > thresh:
                    nil_name = NIL_RE.match(lines[k]).group(1)
                    vis = "private " if ln.startswith("private ") else ""
                    thm_name = ln.split()[2 if vis else 1]
                    sig_lines = lines[start + 1 : j]
                    # Last signature line ends with `<start_n> <start_d> <list_name> = true :=`
                    m_tail = re.match(
                        r"^(.*?)\s+(-?\d+)\s+(\d+)\s+(\w+)\s*=\s*true\s*:=$",
                        sig_lines[-1],
                    )
                    if not m_tail:
                        raise RuntimeError(f"Cannot parse signature tail in {path.name}:{j}: {sig_lines[-1]}")
                    lead_last, start_n_s, start_d_s, list_name = m_tail.groups()
                    prefix_lines = sig_lines[:-1]
                    if lead_last.strip():
                        prefix_lines = prefix_lines + [lead_last]
                    # Strip leading 4 spaces from first line of check_prefix
                    prefix_lines[0] = prefix_lines[0].lstrip()
                    check_prefix = "\n".join(prefix_lines)
                    box_type = "OddFastBox" if "Odd" in cons_name else "EvenFastBox"
                    found.append(
                        {
                            "file": path,
                            "start": start,
                            "end": k + 1,  # exclusive
                            "vis": vis,
                            "thm_name": thm_name,
                            "check_prefix": check_prefix,
                            "start_n": int(start_n_s),
                            "start_d": int(start_d_s),
                            "list_name": list_name,
                            "box_type": box_type,
                            "cons_name": cons_name,
                            "nil_name": nil_name,
                            "b_names": b_names,
                        }
                    )
                i = k + 1
                continue
        i += 1
    return found


def find_list_def_span(lines: list[str], list_name: str) -> tuple[int, int, str, str, list[str]] | None:
    """Find `(private )?def <list_name> : List <BoxType> := [ ... ]` span and box strings."""
    pat = re.compile(rf"^((?:private )?def) {re.escape(list_name)} : List (\w+) :=$")
    for i, ln in enumerate(lines):
        m = pat.match(ln)
        if m:
            kw, box_type = m.group(1), m.group(2)
            j = i + 1
            body_lines = []
            while j < len(lines) and (lines[j].startswith("  ") or lines[j].startswith("   ")):
                body_lines.append(lines[j])
                j += 1
            body = "\n".join(body_lines)
            if " ++ " in body:
                # Already chunked!
                return None
            items = [f"⟨{t}⟩" for t in BOX_TUPLE_RE.findall(body)]
            if not items:
                raise RuntimeError(f"Empty/unparsed list body for {list_name} at line {i+1}")
            return (i, j, kw, box_type, items)
    return None


def make_chunked_def(kw: str, list_name: str, box_type: str, items: list[str], chunk: int) -> list[str]:
    out = []
    cnames = []
    for ci, off in enumerate(range(0, len(items), chunk)):
        cn = f"{list_name}_c{ci}"
        cnames.append(cn)
        out.append(f"{kw} {cn} : List {box_type} :=")
        out.extend(E.fmt_list_wrapped(items[off : off + chunk], indent=2).splitlines())
    cur = "  " + cnames[0]
    app_lines = []
    for cn in cnames[1:]:
        if len(cur) + 4 + len(cn) > 96:
            app_lines.append(cur + " ++")
            cur = "  " + cn
        else:
            cur += " ++ " + cn
    app_lines.append(cur)
    out.append(f"{kw} {list_name} : List {box_type} :=")
    out.extend(app_lines)
    return out


def indent_prefix(check_prefix: str, first_indent: str) -> str:
    """Re-indent check_prefix safely so every line stays <= 98 chars."""
    plines = check_prefix.splitlines()
    out = [first_indent + plines[0].lstrip()]
    for l in plines[1:]:
        out.append("      " + l.lstrip())
    return "\n".join(out)


def make_chunked_thm(info: dict, items: list[str], chunk: int) -> list[str]:
    b_names = info["b_names"]
    assert len(items) == len(b_names), (
        f"Box count mismatch for {info['list_name']}: def={len(items)} vs thm={len(b_names)}"
    )
    boxes = []
    for it in items:
        parts = [x.strip() for x in it[1:-1].split(",")]
        boxes.append((int(parts[0]), int(parts[1]), int(parts[2])))

    n_chunks = (len(b_names) + chunk - 1) // chunk
    cur_n, cur_d = info["start_n"], info["start_d"]
    out = []
    cp = info["check_prefix"]
    cp_ind = indent_prefix(cp, "      ")
    cp_top = indent_prefix(cp, "    ")
    cons_name = info["cons_name"]
    nil_name = info["nil_name"]
    list_name = info["list_name"]
    box_type = info["box_type"]
    thm_name = info["thm_name"]

    for ci in range(n_chunks):
        off = ci * chunk
        end = min(len(b_names), off + chunk)
        ch_names = b_names[off:end]
        cn = f"{list_name}_c{ci}"
        hi_n, hi_d = boxes[end - 1][1], boxes[end - 1][2]
        if ci < n_chunks - 1:
            sn = f"{thm_name}_s{ci}"
            out.append(f"private theorem {sn} {{rest : List {box_type}}}")
            out.append("    (hr :")
            out.extend(cp_ind.splitlines())
            out.append(f"      {hi_n} {hi_d} rest = true) :")
            out.extend(cp_top.splitlines())
            out.append(f"      {cur_n} {cur_d} ({cn} ++ rest) = true :=")
            for bn in ch_names:
                out.append(f"  {cons_name} (by decide) (by decide) {bn} <|")
            out.append("  hr")
        else:
            tn = f"{thm_name}_last"
            out.append(f"private theorem {tn} :")
            out.extend(cp_top.splitlines())
            out.append(f"      {cur_n} {cur_d} {cn} = true :=")
            for bn in ch_names:
                out.append(f"  {cons_name} (by decide) (by decide) {bn} <|")
            out.append(f"  {nil_name} (by decide)")
        cur_n, cur_d = hi_n, hi_d

    out.append(f"{info['vis']}theorem {thm_name} :")
    out.extend(cp_top.splitlines())
    out.append(f"      {info['start_n']} {info['start_d']} {list_name} = true :=")
    for ci in range(n_chunks - 1):
        out.append(f"  {thm_name}_s{ci} <|")
    out.append(f"  {thm_name}_last")
    return out


def patch_files(files: list[Path], out_dir: Path, thresh: int, chunk: int, dry_run: bool) -> dict:
    # 1. Scan for all >thresh theorems
    all_infos = []
    for p in files:
        all_infos.extend(parse_deep_theorems(p, thresh))

    # 2. Locate defining files and extract box items for every needed list_name
    list_defs: dict[tuple[Path, str], tuple[int, int, str, str, list[str]]] = {}
    thm_items: dict[int, list[str]] = {}
    for idx, info in enumerate(all_infos):
        p = info["file"]
        ln = info["list_name"]
        # Check same file first, then imported Core file
        cand_files = [p]
        m_core = IMPORT_CORE_RE.search(p.read_text(encoding="utf-8"))
        if m_core:
            cand_files.append(out_dir / f"{m_core.group(1)}.lean")
        found_def = None
        for cf in cand_files:
            key = (cf, ln)
            if key in list_defs:
                found_def = list_defs[key]
                break
            if cf.is_file():
                res = find_list_def_span(cf.read_text(encoding="utf-8").splitlines(), ln)
                if res is not None:
                    list_defs[key] = res
                    found_def = res
                    break
        if found_def is None:
            raise RuntimeError(f"Could not find unchunked def for {ln} referenced in {p.name}")
        thm_items[idx] = found_def[4]

    # 3. Group edits per file (line replacements applied bottom-to-top!)
    edits_by_file: dict[Path, list[tuple[int, int, list[str]]]] = {}
    for (cf, ln), (s, e, kw, box_type, items) in list_defs.items():
        edits_by_file.setdefault(cf, []).append(
            (s, e, make_chunked_def(kw, ln, box_type, items, chunk))
        )
    for idx, info in enumerate(all_infos):
        edits_by_file.setdefault(info["file"], []).append(
            (info["start"], info["end"], make_chunked_thm(info, thm_items[idx], chunk))
        )

    modified = sorted(edits_by_file.keys())
    if not dry_run:
        for fp in modified:
            lines = fp.read_text(encoding="utf-8").splitlines()
            edits = sorted(edits_by_file[fp], key=lambda x: x[0], reverse=True)
            # Check non-overlapping
            for a, b in zip(edits, edits[1:]):
                assert b[1] <= a[0], f"Overlapping edits in {fp.name}: {b[:2]} vs {a[:2]}"
            for s, e, rep in edits:
                lines[s:e] = rep
            new_text = "\n".join(lines) + "\n"
            bad = [(ln_i + 1, len(l), l) for ln_i, l in enumerate(new_text.splitlines()) if len(l) > 100]
            if bad:
                raise RuntimeError(
                    f"Patched {fp.name} has line >100 chars! L{bad[0][0]} ({bad[0][1]}): {bad[0][2]}"
                )
            fp.write_text(new_text, encoding="utf-8")

    return {
        "theorems_patched": len(all_infos),
        "lists_chunked": len(list_defs),
        "files_modified": modified,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Retro-patch >thresh cons chains to <=chunk step lemmas")
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--thresh", type=int, default=80)
    ap.add_argument("--chunk", type=int, default=60)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("files", nargs="*", help="Optional specific .lean files (default: all Bootstrap3D*.lean)")
    args = ap.parse_args()

    if args.files:
        targets = [Path(f) for f in args.files]
    else:
        targets = sorted(args.out_dir.glob("Bootstrap3D*.lean"))

    res = patch_files(targets, args.out_dir, args.thresh, args.chunk, args.dry_run)
    print(
        f"{'DRY-RUN ' if args.dry_run else ''}OK: patched {res['theorems_patched']} theorems, "
        f"{res['lists_chunked']} lists across {len(res['files_modified'])} files."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
