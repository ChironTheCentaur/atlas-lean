#!/usr/bin/env python3
"""
Turnkey assembler & preflight verifier for the Frontier 2 (`P46-C2b-7`) unconditional
3D Ising closed 2D island capstone PR (`feat/p46c2b-capstone-island`).

Usage:
  python3 assemble_capstone_pr.py --repo /path/to/atlas-lean --status
  python3 assemble_capstone_pr.py --repo /path/to/atlas-lean --dry-run
  python3 assemble_capstone_pr.py --repo /path/to/atlas-lean --assemble [--include-staging]
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_coverage  # noqa: E402
import emit_slab_gluing  # noqa: E402

CRIT_REL = Path("PhyslibExt/CondensedMatter/IsingModel/Criticality")
TEST_REL = Path("PhyslibExtTest/CondensedMatter/IsingModel/Criticality")
TEMPLATES_DIR = HERE / "capstone_templates"

# Only emitted certificate modules & shared EqTables may be imported from staging/verified branches.
ALLOWED_TILE_RE = re.compile(
    r"^PhyslibExt/CondensedMatter/IsingModel/Criticality/"
    r"Bootstrap3D(TopSlab|BottomSlab|LeftBase|LeftM|LeftTop|EqTableL\d+S\d+).*\.lean$"
)

PROTECTED_CORE_FILES = {
    "Bootstrap3DFastKernelCert.lean",
    "Bootstrap3DHalfPoleSchurCert.lean",
    "Bootstrap3DHalfPoleIsoCert.lean",
    "Bootstrap3DFreeScalarSplitCert.lean",
    "Bootstrap3DFastDiagODECert.lean",
    "Bootstrap3DMixedIslandPDEBridge.lean",
    "Bootstrap3DMixedIslandBox.lean",
    "Bootstrap3DIsingIslandCapstone.lean",
    "Bootstrap3DIsingPDEUncond.lean",
}

FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|maxHeartbeats|maxRecDepth|unsafe|implemented_by)\b"
)


def run(cmd: list[str], cwd: Path, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=check)


def fetch_fleet_refs(repo: Path) -> None:
    run(
        [
            "git",
            "fetch",
            "origin",
            "refs/heads/verified/*:refs/remotes/origin/verified/*",
            "refs/heads/staging/*:refs/remotes/origin/staging/*",
            "refs/heads/data/*:refs/remotes/origin/data/*",
            "refs/heads/tools/*:refs/remotes/origin/tools/*",
        ],
        cwd=repo,
        check=False,
    )


def list_remote_branches(repo: Path, prefix: str) -> list[tuple[str, str]]:
    res = run(
        [
            "git",
            "for-each-ref",
            "--format=%(refname:short) %(objectname:short)",
            f"refs/remotes/origin/{prefix}*",
        ],
        cwd=repo,
    )
    out = []
    for line in res.stdout.splitlines():
        if line.strip():
            ref, sha = line.strip().split()[:2]
            out.append((ref, sha))
    return sorted(out)


def print_status(repo: Path) -> None:
    print("=== Fleet Remote Branches ===")
    for label, pref in [
        ("verified/p46c2b-*", "verified/p46c2b"),
        ("staging/p46c2b-*", "staging/p46c2b"),
        ("data/p46c1-*", "data/p46c1"),
        ("tools/p46c2b-*", "tools/p46c2b"),
    ]:
        refs = list_remote_branches(repo, pref)
        print(f"  [{label}] ({len(refs)}):")
        for ref, sha in refs:
            print(f"    {ref:48s} @ {sha}")


def collect_branch_files(repo: Path, refs: list[str]) -> dict[str, tuple[str, str]]:
    """Collect allowed emitted Lean files as `(ref, blob_sha)` via `git ls-tree`; error on conflicts."""
    files: dict[str, tuple[str, str]] = {}
    conflicts: list[tuple[str, str, str]] = []
    for ref in refs:
        ls = run(["git", "ls-tree", "-r", ref, str(CRIT_REL)], cwd=repo)
        for line in ls.stdout.splitlines():
            if not line.strip():
                continue
            meta, rel = line.split("\t", 1)
            if not ALLOWED_TILE_RE.match(rel):
                continue
            base = Path(rel).name
            if base in PROTECTED_CORE_FILES:
                continue
            blob_sha = meta.split()[2]
            if rel in files:
                prev_ref, prev_sha = files[rel]
                if prev_sha != blob_sha:
                    conflicts.append((rel, prev_ref, ref))
            else:
                files[rel] = (ref, blob_sha)
    if conflicts:
        print("ERROR: Conflicting non-identical files across branches:", file=sys.stderr)
        for rel, r1, r2 in conflicts[:20]:
            print(f"  {rel}: {r1} != {r2}", file=sys.stderr)
        raise SystemExit(2)
    return files


def materialize_blobs(repo: Path, files: dict[str, tuple[str, str]]) -> int:
    """Write blobs whose git object SHA differs from the on-disk file, using `git cat-file --batch`."""
    to_write: list[tuple[str, str]] = []
    for rel, (_, sha) in sorted(files.items()):
        dst = repo / rel
        if dst.exists():
            data = dst.read_bytes()
            hdr = f"blob {len(data)}\0".encode("ascii")
            if hashlib.sha1(hdr + data).hexdigest() == sha:
                continue
        to_write.append((rel, sha))
    if not to_write:
        return 0
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"],
        cwd=repo,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    assert proc.stdin is not None and proc.stdout is not None
    for _, sha in to_write:
        proc.stdin.write(f"{sha}\n".encode("ascii"))
    proc.stdin.close()
    for rel, _ in to_write:
        header = proc.stdout.readline().decode("ascii").strip()
        size = int(header.split()[2])
        content = proc.stdout.read(size)
        proc.stdout.read(1)  # trailing LF
        (repo / rel).write_bytes(content)
    proc.wait()
    if proc.returncode != 0:
        raise RuntimeError(f"git cat-file --batch failed with exit {proc.returncode}")
    return len(to_write)


def polish_b1aab0(repo: Path, dry_run: bool) -> int:
    target = repo / CRIT_REL / "Bootstrap3DBottomSlabB1aab0.lean"
    if not target.exists():
        return 0
    src = target.read_text(encoding="utf-8")
    n = src.count(" $")
    if n == 0:
        return 0
    patched = src.replace(" $", " <|")
    bad = [i + 1 for i, l in enumerate(patched.splitlines()) if len(l) > 100]
    if bad:
        raise RuntimeError(f"B1aab0 polish created >100-char lines: {bad[:5]}")
    if not dry_run:
        target.write_text(patched, encoding="utf-8")
    return n


def audit_lean_files(repo: Path, paths: list[Path]) -> int:
    errors = 0
    for p in paths:
        txt = p.read_text(encoding="utf-8")
        lines = txt.splitlines()
        long_lines = [i + 1 for i, l in enumerate(lines) if len(l) > 100]
        if long_lines:
            print(f"FAIL [>100 chars] {p.relative_to(repo)}: lines {long_lines[:5]}", file=sys.stderr)
            errors += 1
        # Ignore comments/docstrings for forbidden check except exact tokens on code lines
        for idx, line in enumerate(lines, 1):
            stripped = line.strip()
            if stripped.startswith("--") or stripped.startswith("/-") or stripped.startswith("*"):
                continue
            if p.parent.name == "Criticality" and "PhyslibExtTest" not in str(p):
                m = FORBIDDEN_RE.search(line)
                if m:
                    print(
                        f"FAIL [forbidden `{m.group(1)}`] {p.relative_to(repo)}:{idx}",
                        file=sys.stderr,
                    )
                    errors += 1
        if "PhyslibExtTest" not in str(p) and " $" in txt:
            print(f"FAIL [dollar operator ` $`] {p.relative_to(repo)}", file=sys.stderr)
            errors += 1
    return errors


def main() -> int:
    ap = argparse.ArgumentParser(description="Assemble & verify P46-C2b-7 capstone PR")
    ap.add_argument("--repo", type=Path, default=Path("/home/antigravity/ci-worktree"))
    ap.add_argument("--no-fetch", action="store_true")
    ap.add_argument("--status", action="store_true", help="Print fleet branch status and exit")
    ap.add_argument("--include-staging", action="store_true", help="Include staging/p46c2b-* in addition to verified/p46c2b-*")
    ap.add_argument("--use-working-tree", action="store_true", help="Skip git branch import; use tiles already on disk")
    ap.add_argument("--allow-partial", action="store_true", help="Emit only 100%%-covered slabs without failing on uncovered slabs")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--assemble", action="store_true", help="Materialize tiles, slab gluings, capstone, and tests")
    args = ap.parse_args()

    repo = args.repo.resolve()
    if not args.no_fetch:
        fetch_fleet_refs(repo)

    print_status(repo)
    if args.status and not args.assemble and not args.dry_run:
        return 0

    if not args.use_working_tree:
        refs = [r for r, _ in list_remote_branches(repo, "verified/p46c2b")]
        if args.include_staging:
            existing_suffixes = {r.split("verified/", 1)[1] for r in refs}
            for r, _ in list_remote_branches(repo, "staging/p46c2b"):
                suf = r.split("staging/", 1)[1]
                if suf not in existing_suffixes:
                    refs.append(r)
        print(f"\nSelected {len(refs)} branch(es) for tile collection: {refs}")
        if refs:
            files = collect_branch_files(repo, refs)
            print(f"Collected {len(files)} unique allowed emitted Lean files (0 conflicts).")
            if args.assemble and not args.dry_run:
                written = materialize_blobs(repo, files)
                print(f"Materialized {written} updated/new tile files into {repo / CRIT_REL}")

    n_b1 = polish_b1aab0(repo, dry_run=args.dry_run or not args.assemble)
    if n_b1:
        action = "Would replace" if (args.dry_run or not args.assemble) else "Replaced"
        print(f"{action} {n_b1} ` $` -> ` <|` in Bootstrap3DBottomSlabB1aab0.lean.")

    # Exact rational 2D coverage check
    crit_dir = repo / CRIT_REL
    check_coverage.OUT_DIR = crit_dir
    rects = check_coverage.collect_rects()
    print(f"\n=== Exact Rational 2D Coverage ({len(rects)} tile theorems) ===")
    ok_top = check_coverage.check_region(
        "Top Slab hT [0.5170,0.5184]x[1.425,1.46]",
        rects, Fraction(5170, 10000), Fraction(5184, 10000), Fraction(1425, 1000), Fraction(1460, 1000),
    )
    ok_bot = check_coverage.check_region(
        "Bottom Slab hB [0.5170,0.5184]x[0.5,1.4]",
        rects, Fraction(5170, 10000), Fraction(5184, 10000), Fraction(5, 10), Fraction(14, 10),
    )
    ok_left = check_coverage.check_region(
        "Left Slab hL [0.500,0.517]x[0.50,1.46]",
        rects, Fraction(5000, 10000), Fraction(5170, 10000), Fraction(5, 10), Fraction(146, 100),
    )

    all_covered = ok_top and ok_bot and ok_left
    if not all_covered and not args.allow_partial:
        print("\nCoverage incomplete (remaining holes shown above). Re-run once Wave 1C finishes,")
        print("or pass --allow-partial to test-emit already-closed slabs.")
        return 1

    # Emit KD-tree slab gluings + planted-gap control
    tiles = emit_slab_gluing.load_tiles(crit_dir)
    slab_specs = [
        ("top", "Bootstrap3DTopSlab.lean", "ising_top_slab_excluded", ok_top),
        ("bottom", "Bootstrap3DBottomSlab.lean", "ising_bottom_slab_excluded", ok_bot),
        ("left", "Bootstrap3DLeftSlab.lean", "ising_left_slab_excluded", ok_left),
    ]
    generated: list[Path] = []
    for slab_name, fname, thm_name, is_ok in slab_specs:
        if not is_ok:
            print(f"Skipping uncovered slab `{slab_name}` (--allow-partial).")
            continue
        a, b, c, d = emit_slab_gluing.SLABS[slab_name]
        tree = emit_slab_gluing.build_kd_cover(tiles, a, b, c, d)
        used = sorted(emit_slab_gluing.used_tiles(tree), key=lambda t: (t.mod, t.thm))
        leaves, depth = emit_slab_gluing.tree_stats(tree)
        broken = 0
        for drop in used:
            sub = [t for t in tiles if t != drop]
            try:
                emit_slab_gluing.build_kd_cover(sub, a, b, c, d)
            except ValueError:
                broken += 1
        print(
            f"SLAB `{slab_name}`: {len(used)} tiles, {leaves} KD-leaves, depth {depth}; "
            f"planted-gap {broken}/{len(used)} broke cover."
        )
        if broken == 0:
            print(f"FAIL: planted-gap control broke 0 tiles on `{slab_name}`!", file=sys.stderr)
            return 1
        code = emit_slab_gluing.emit_slab_lean(slab_name, thm_name, tree, a, b, c, d)
        out_path = crit_dir / fname
        if args.assemble and not args.dry_run:
            out_path.write_text(code, encoding="utf-8")
            generated.append(out_path)
            print(f"  Wrote {out_path.relative_to(repo)} ({len(code.splitlines())} lines)")

    if all_covered and args.assemble and not args.dry_run:
        cap_dst = crit_dir / "Bootstrap3DIslandCapstone.lean"
        test_dst = repo / TEST_REL / "Bootstrap3DIslandCapstoneUncond.lean"
        shutil.copy2(TEMPLATES_DIR / "Bootstrap3DIslandCapstone.lean", cap_dst)
        shutil.copy2(TEMPLATES_DIR / "Bootstrap3DIslandCapstoneUncond.lean", test_dst)
        generated.extend([cap_dst, test_dst])
        print(f"  Installed {cap_dst.relative_to(repo)} and {test_dst.relative_to(repo)}")

    if generated:
        print(f"\n=== Auditing {len(generated)} generated/installed files ===")
        errs = audit_lean_files(repo, generated)
        if errs:
            return 1
        cp = run(["python3", "scripts/check_copyright.py"] + [str(p) for p in generated], cwd=repo, check=False)
        if cp.returncode != 0:
            print(cp.stdout, cp.stderr, file=sys.stderr)
            return 1
        print("All generated/installed files passed <=100-char, forbidden-token, and copyright checks!")

    if all_covered:
        print(
            "\n=== READY FOR FINAL BUILD & PR ===\n"
            "  1. lake build PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIslandCapstone \\\n"
            "                PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DIslandCapstoneUncond\n"
            "  2. scripts/check.sh preflight && scripts/check.sh build\n"
            "  3. git push -u origin feat/p46c2b-capstone-island\n"
            "  4. gh pr create --draft --base feat/p46c2b-bi-centered-verifiers --head feat/p46c2b-capstone-island\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
