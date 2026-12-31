#!/usr/bin/env python3
"""BB5c rung R4 gate (atlas-lean): the c26 cover certificate (`cover : C26CoverCheck`), same
bordered integer Bareiss chain as C18. Derived from R3b's gate_r3b.py (c18 -> c26 parameters).
Fails closed; prints VERDICT PASS|FAIL, or PART <steps> PASS|FAIL when STEPS restricts the run
(the c26 kernel run is ~80 CPU-h, so steps 1, 3 and 8 run on the machine that built it and the
rest anywhere; both parts print the sha256 of every production file and twin and of the c26 module
concatenation, which must agree).

c26 modules are committed at scripts/rounding_search/C26 (outside every Lake library, so CI does
not build them) and staged to MathlibExtTest/.../C26 by stage_c26.sh (or make_cover.sh); the bytes
checked are the staged files, bound in step 6 to the committed copy, to C26.SHA256SUMS and to a
fresh regeneration; deposit files bound by the committed DEPOSIT_C26.SHA256SUMS.

Production modules: LinearAlgebra/Matrix/SymmetricEliminationBorder.lean and
RoundingSearch/{FastCount,FastLevel,FastData}.lean; test twins of the first three; the generated
c26 modules MathlibExtTest/.../RoundingSearch/C26/*.lean (theorem `cover : C26CoverCheck`).
 1. build rc=0 of production + twins with no warning/error located in them; build rc=0 of
    C26.Cover (the full kernel run, normally already done by runmods_r3.py) with no warning/error
    located in a C26 module;
 2. no sorry/admit/maxHeartbeats/native_decide token, no axiom/opaque, lines <= 100 chars, in the
    production files, the twins and every C26 module;
 3. per production module, theorem set == guard set of its twin, every guard std-only;
    `#print axioms cover` lists only {propext, Classical.choice, Quot.sound};
 4. sorry plants: every production theorem in turn; EXACTLY the text-derived dependent set of
    guarded theorems must turn red (sets compared, not sizes);
 5. kernel plants on the c26 data: gen_r3.py --plant flipbit|threshold|perm at level 5 (Step05_0
    regenerated), one alive flag of level 5 cleared (Lag05_0): each build must fail;
 6. data binding: the 13 deposit files are bound by sha256 (committed DEPOSIT_C26.SHA256SUMS);
    a fresh gen_r3.py (levels 2..12) + mkmods_r3.py run is byte-identical to every C26 module and
    MODULES.json in the working tree, and those equal the committed C26.SHA256SUMS; a
    one-character change is caught;
 7. statement pin (#check of production theorems, #print of defs, C26CoverCheck, CoverCheck)
    with a planted change caught (the type of `cover` is checked in step 3);
 8. kernel plant on Cover (one sign of a final certificate flipped): needs every C26 module
    built, so it runs with steps 1 + 3 (the Step/Lag plants of step 5 need only levels <= 5).
Restores every file and checks the restored bytes.
"""
import hashlib, json, os, re, subprocess, sys, tempfile, shutil

G = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ.get("REPO", os.path.dirname(os.path.dirname(G)))
GEN = os.path.join(REPO, "scripts", "rounding_search")
TAG, EN, ED, UP = "c26", 13, 50, "C26"
CDIR = os.environ.get("C26DIR", "/home/user/deposit/d/sphere-packing-dimension-4-data/certificates/stability/c26")
STEPS = set(os.environ.get("STEPS", "12345678"))
os.chdir(REPO)
os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"]
STD = {"propext", "Classical.choice", "Quot.sound"}
RS = "MathlibExt/Geometry/SpherePackingDimensionFour/RoundingSearch/"
BD = "MathlibExt/LinearAlgebra/Matrix/SymmetricEliminationBorder.lean"
FC, FL, FD = RS + "FastCount.lean", RS + "FastLevel.lean", RS + "FastData.lean"
tw = lambda f: f.replace("MathlibExt/", "MathlibExtTest/", 1)
PROD = [BD, FC, FL, FD]
TWINS = [tw(BD), tw(FC), tw(FL)]
# C26_LIB=1: check the copy staged INTO MathlibExt by stage_c26_lib.sh (module prefix renamed, bound to
# C26_LIB.SHA256SUMS there); steps 1, 3, 8 only, since step 5/6 regenerate under the MathlibExtTest names.
LIBMODE = os.environ.get("C26_LIB") == "1"
CMP = ("MathlibExt" if LIBMODE else "MathlibExtTest") + "/Geometry/SpherePackingDimensionFour/RoundingSearch/C26"
if LIBMODE and STEPS - set("138"):
    sys.exit("C26_LIB=1 runs steps 1, 3 and 8 only (STEPS=138)")
CNS = CMP.replace("/", ".")
CMODS = sorted(f for f in os.listdir(CMP) if f.endswith(".lean") and not f.startswith("GatePlant"))
mod = lambda f: f[:-5].replace("/", ".")
verdict = ["PASS"]


def fail(msg):
    print("  FAIL:", msg, flush=True)
    verdict[0] = "FAIL"


def sh(cmd):
    r = subprocess.run(cmd, shell=True, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def sha(f):
    return hashlib.sha256(open(f, "rb").read()).hexdigest()


def build(mods):
    return sh("lake build " + " ".join(mods))


print("head", sh("git rev-parse HEAD")[1].strip(), "steps", "".join(sorted(STEPS)))
watched = PROD + TWINS + [os.path.join(CMP, c) for c in CMODS] + [os.path.join(CMP, "MODULES.json")]
orig = {f: open(f, "rb").read() for f in watched}
for f in PROD + TWINS:
    print(sha(f), f)
print("c26 modules", len(CMODS), "sha256 of their concatenation",
      hashlib.sha256(b"".join(orig[os.path.join(CMP, c)] for c in CMODS)).hexdigest())
own_re = lambda files: re.compile(r"^(warning|error): (" + "|".join(re.escape(f) for f in files) + ")")

# 1. builds
if "1" in STEPS:
    rc, log = build([mod(f) for f in PROD + TWINS])
    own = [l for l in log.splitlines() if own_re(PROD + TWINS).match(l)]
    print(f"[1] production + twins build rc={rc} own warnings/errors={len(own)}", flush=True)
    if rc != 0 or own:
        fail("build"); print("\n".join(own[:10]) or log[-2000:])
    rc, log = build([CNS + ".Cover"])
    own = [l for l in log.splitlines() if re.match(r"^(warning|error): " + re.escape(CMP), l)]
    print(f"[1] C26.Cover build rc={rc} own warnings/errors={len(own)}", flush=True)
    if rc != 0 or own:
        fail("C26 build"); print("\n".join(own[:10]) or log[-2000:])

# 2. tokens
if "2" in STEPS:
    for f in PROD + TWINS + [os.path.join(CMP, c) for c in CMODS]:
        s = open(f).read()
        nbad = len(re.findall(r"\b(sorry|admit|maxHeartbeats|native_decide)\b", s))
        nax = len(re.findall(r"^(axiom|opaque) ", s, re.M))
        nlong = sum(len(l) > 100 and not l.startswith("info: '") for l in s.split("\n"))
        if nbad or nax or nlong or f in PROD + TWINS:
            print(f"[2] {f}: bad tokens={nbad} axiom/opaque={nax} lines>100={nlong}")
        if nbad or nax or nlong:
            fail("tokens/axioms/long lines in " + f)
    print(f"[2] checked {len(PROD) + len(TWINS) + len(CMODS)} files")

thm_re = re.compile(r"^(?:@\[[^\]]*\] )?theorem (\S+)", re.M)
info_re = re.compile(r"info: '[^']+'\n(?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))")
thms = {f: sorted(thm_re.findall(open(f).read())) for f in PROD}

# 3. guards
if "3" in STEPS:
    for f in PROD[:3]:
        t = open(tw(f)).read()
        guards = sorted(re.findall(r"^#print axioms (\S+)", t, re.M))
        infos = info_re.findall(t)
        std = all(({a.strip() for a in i[0].split(",")} if i[0] else set()) <= STD for i in infos)
        ok = thms[f] == guards and len(infos) == len(guards) and std
        print(f"[3] {f}: theorems={len(thms[f])} guards={len(guards)} same-set={thms[f] == guards} "
              f"infos={len(infos)} all-std={std}")
        if not ok:
            fail("guards " + f)
    if thms[FD]:
        fail("FastData has theorems without a twin: " + str(thms[FD]))
    tmp = tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, dir=REPO)
    tmp.write(f"import {CNS}.Cover\nset_option pp.fullNames true\n#check @{CNS}.cover\n"
              f"#print axioms {CNS}.cover\n"); tmp.close()
    rc, out = sh(f"lake env lean {tmp.name}")
    os.unlink(tmp.name)
    m = re.search(r"'" + re.escape(CNS) + r"\.cover' depends on axioms: \[([^\]]*)\]", out)
    ax = {a.strip() for a in m.group(1).split(",")} if m else None
    print(f"[3] cover axioms: {sorted(ax) if ax is not None else out[:500]}")
    if ax is None or not ax <= STD:
        fail("cover axioms")
    ty = re.search(re.escape(CNS) + r"\.cover\s*:\s*(\S+)", out)
    print(f"[3] cover type: {ty.group(1) if ty else out[:300]}")
    if not ty or ty.group(1) != "MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C26CoverCheck":
        fail("cover type")


def strip_comments(s):
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def decl_blocks(files):
    body, kind = {}, {}
    for f in files:
        src = strip_comments(open(f).read())
        ds = [(m.start(), m.group(1), m.group(2)) for m in re.finditer(
            r"^(?:@\[[^\]]*\] )?(?:private )?(?:noncomputable )?"
            r"(theorem|def|abbrev|structure|instance) (\S+)", src, re.M)]
        ends = [d[0] for d in ds[1:]] + [len(src)]
        for (st, k, n), e in zip(ds, ends):
            body[n], kind[n] = src[st:e], k
    return body, kind


def dependents(planted, files):
    body, kind = decl_blocks(files)
    names = list(body)
    pat = {m: re.compile(r"(?<![\w.])" + re.escape(m) + r"(?![\w'])") for m in names}
    refs = {n: {m for m in names if m != n and pat[m].search(body[n][len(n) + 8:])} for n in names}
    out, changed = {planted}, True
    while changed:
        changed = False
        for n in names:
            if n not in out and refs[n] & out:
                out.add(n); changed = True
    return {n for n in out if kind[n] == "theorem"}


def plant_sorry(f, name):
    s = open(f).read()
    m = re.search(r"^(?:@\[[^\]]*\] )?theorem " + re.escape(name) + r"(?![\w'])", s, re.M)
    if not m:
        return False
    i = m.start()
    k = s.find("\n\n", i)
    blk = s[i:k]
    cands = [(blk.find(":= by\n"), ":"), (blk.find("\n  | "), "|")]
    cands = [c for c in cands if c[0] >= 0]
    if cands:
        j, kd = min(cands)
        new = blk[:j] + (":= by\n  sorry" if kd == ":" else " := by\n  sorry")
    else:
        j2 = re.search(r":=\s*$", blk, re.M) or re.search(r":= ", blk)
        if not j2:
            return False
        new = blk[:j2.start()] + ":= by\n  sorry"
    open(f, "w").write(s[:i] + new + s[k:])
    return True


# 4. sorry plants
if "4" in STEPS:
    guarded = set().union(*(set(thms[f]) for f in PROD[:3]))
    for f in PROD[:3]:
        for name in thms[f]:
            exp = dependents(name, PROD) & guarded
            if not plant_sorry(f, name):
                fail(f"could not plant {name}"); continue
            rc, log = build([mod(t) for t in TWINS])
            got = set(re.findall(r"\.([\w']+)'\s*depends on axioms: \[[^\]]*sorryAx", log))
            open(f, "wb").write(orig[f])
            ok = rc != 0 and got == exp
            print(f"[4] sorry plant {name}: rc={rc} red={len(got)} expected={len(exp)} "
                  f"{'RED-AS-EXPECTED' if ok else 'MISMATCH'}", flush=True)
            if not ok:
                fail(f"plant {name}: got {sorted(got)} expected {sorted(exp)}")


# 5. kernel plants (on copies named GatePlant*, so no committed module or its build is touched)
def kbuild(label, copies, target):
    """copies: {module name: text}; every C26 import of a copied module is redirected to the copy."""
    made = []
    for name, txt in copies.items():
        for other in copies:
            txt = txt.replace(f"{CNS}.{other[len('GatePlant'):]}\n", f"{CNS}.{other}\n")
        fn = os.path.join(CMP, name + ".lean")
        open(fn, "w").write(txt); made.append(fn)
    rc, log = build([CNS + "." + target])
    for fn in made:
        os.unlink(fn)
    sh("find .lake/build -path '*/RoundingSearch/C26/GatePlant*' -delete")
    # the planted certificate must be what fails: a decide that evaluates to false, or (seen on
    # the Step plants) one whose evaluation no longer reaches `true`
    red = rc != 0 and re.search(r"Tactic `decide` (proved that the proposition|failed to reduce)", log)
    print(f"[5] kernel plant {label}: {target} build rc={rc} {'RED-AS-EXPECTED' if red else 'NOT CAUGHT'}",
          flush=True)
    if not red:
        fail("kernel plant " + label)


def cp(name, txt=None):
    return {"GatePlant" + name: txt if txt is not None else orig[os.path.join(CMP, name + ".lean")].decode()}


def regen(d, plant=None, levels=range(2, 13)):
    """gen_r3.py for the levels into d/gen, then mkmods_r3.py into d/root; returns the C26 dir."""
    os.makedirs(d + "/gen", exist_ok=True)
    for k1 in levels:
        extra = f" --plant {plant}" if plant and k1 == 5 else ""
        rc, out = sh(f"python3 -I {GEN}/gen_r3.py {CDIR} {EN} {ED} {k1} {d}/gen {TAG}_L{k1:02d}{extra}")
        if rc != 0:
            fail(f"gen_r3 level {k1} rc={rc}: {out[-500:]}"); return None
        if plant and k1 == 5 and "planted None" in out:
            fail(f"plant {plant} not planted"); return None
    rc, out = sh(f"python3 -I {GEN}/mkmods_r3.py {d}/gen {TAG} {EN} {ED} {CDIR} {d}/root {CMP}")
    if rc != 0:
        fail(f"mkmods rc={rc}: {out[-500:]}"); return None
    return os.path.join(d, "root", CMP)


fresh = tempfile.mkdtemp(prefix="c26gate")
if "5" in STEPS or "6" in STEPS:
    cdir_fresh = regen(fresh + "/clean")
if "5" in STEPS and cdir_fresh:
    for kind in ["flipbit", "threshold", "perm"]:
        d = fresh + "/" + kind
        os.makedirs(d + "/gen", exist_ok=True)
        for fn in os.listdir(fresh + "/clean/gen"):
            shutil.copy(fresh + "/clean/gen/" + fn, d + "/gen/" + fn)
        rc, out = sh(f"python3 -I {GEN}/gen_r3.py {CDIR} {EN} {ED} 5 {d}/gen {TAG}_L05 --plant {kind}")
        print(f"[5] gen --plant {kind}: rc={rc} {out.strip().splitlines()[-1][-120:] if out.strip() else ''}")
        if rc != 0 or "planted None" in out:
            fail(f"plant {kind} not planted"); continue
        rc, out = sh(f"python3 -I {GEN}/mkmods_r3.py {d}/gen {TAG} {EN} {ED} {CDIR} {d}/root {CMP}")
        f = os.path.join(CMP, "Step05_0.lean")
        new = open(os.path.join(d, "root", f)).read()
        if new.encode() == orig[f]:
            fail(f"plant {kind}: Step05_0 unchanged"); continue
        changed = [c for c in CMODS if open(os.path.join(d, "root", CMP, c), "rb").read()
                   != orig[os.path.join(CMP, c)]]
        print(f"[5] plant {kind}: modules changed {changed}")
        kbuild(f"gen --plant {kind} (level 5)", cp("Step05_0", new), "GatePlantStep05_0")
    f = os.path.join(CMP, "Lev05.lean")
    s = orig[f].decode()
    i = s.index("def U05_b0")
    m = re.compile(r"0x([0-9a-f]+)").search(s, i)
    w = int(m.group(1), 16)
    if w & 1:
        kbuild("first alive flag of level 5 cleared",
               {**cp("Lev05", s[:m.start()] + hex(w ^ 1) + s[m.end():]), **cp("Lag05_0")},
               "GatePlantLag05_0")
    else:
        fail("Lev05 first code is not alive: plant not placed")
if "8" in STEPS:
    f = os.path.join(CMP, "Cover.lean")
    s = orig[f].decode()
    i = s.index("def finals")
    j = s.index("[1, ", i)
    kbuild("first sign of the first final certificate flipped", cp("Cover", s[:j] + "[-1, " + s[j + 4:]),
           "GatePlantCover")

# 6. data binding
if "6" in STEPS:
    exp = {}
    for l in open(os.path.join(GEN, "DEPOSIT_C26.SHA256SUMS")):
        h, fn = l.split()
        if fn.startswith("c26/"):
            exp[fn[4:]] = h
    got = {fn: sha(os.path.join(CDIR, fn)) for fn in sorted(os.listdir(CDIR))}
    print(f"[6] deposit files {len(got)}; key sets equal {set(got) == set(exp)}; "
          f"hashes equal {got == exp}")
    if got != exp:
        fail("deposit hashes")
    if cdir_fresh:
        fr = sorted(os.listdir(cdir_fresh))
        same_set = fr == sorted(CMODS + ["MODULES.json"])
        diff = [c for c in fr if c in [*CMODS, "MODULES.json"] and
                open(os.path.join(cdir_fresh, c), "rb").read() != orig[os.path.join(CMP, c)]]
        print(f"[6] fresh generator: file sets equal {same_set}; differing files {diff}")
        if not same_set or diff:
            fail("data binding")
        sums = {}
        for l in open(os.path.join(GEN, UP + ".SHA256SUMS")):
            h, fn = l.split()
            sums[fn] = h
        tree = {c: hashlib.sha256(orig[os.path.join(CMP, c)]).hexdigest()
                for c in CMODS + ["MODULES.json"]}
        print(f"[6] committed {UP}.SHA256SUMS: {len(sums)} entries; key sets equal "
              f"{set(sums) == set(tree)}; hashes equal {sums == tree}")
        if sums != tree:
            fail("working-tree modules differ from the committed SHA256SUMS")
        kept = os.path.join(GEN, UP)
        kfiles = sorted(os.listdir(kept)) if os.path.isdir(kept) else []
        same_k = kfiles == sorted(tree) and all(
            open(os.path.join(kept, c), "rb").read() == orig[os.path.join(CMP, c)] for c in tree)
        print(f"[6] committed copy scripts/rounding_search/{UP}: {len(kfiles)} files; "
              f"identical to the working tree {same_k}")
        if not same_k:
            fail("committed copy differs from the working-tree modules")
        f = os.path.join(CMP, "Step09_0.lean")
        pl = orig[f].replace(b"0x", b"0x1", 1)
        caught = pl != open(os.path.join(cdir_fresh, "Step09_0.lean"), "rb").read()
        print(f"[6] data-binding plant (one digit added to Step09_0): {'CAUGHT' if caught else 'NOT CAUGHT'}")
        if not caught:
            fail("data-binding plant")
shutil.rmtree(fresh, ignore_errors=True)

# 7. statement pin
if "7" in STEPS:
    lines = [f"import {mod(FL)}", f"import {mod(FD)}", f"import {mod(RS + 'Defs.lean')}",
             "open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch",
             "open MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia",
             "set_option pp.oneline false"]
    for f in PROD:
        src = open(f).read()
        lines += [f"#check @{n}" for n in thm_re.findall(src)]
        lines += [f"#print {n}" for n in re.findall(
            r"^(?:@\[[^\]]*\] )?(?:noncomputable )?(?:def|abbrev|structure) (\S+)", src, re.M)]
    lines += ["#print C26CoverCheck", "#print CoverCheck"]
    tmp = tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, dir=REPO)
    tmp.write("\n".join(lines) + "\n"); tmp.close()
    rc, out = sh(f"lake env lean {tmp.name}")
    os.unlink(tmp.name)
    pin = os.path.join(G, "STATEMENTS_C26.pinned")
    if re.search(r"(^|:)\s*error", out, re.M) or rc != 0:
        fail(f"statement elaboration rc={rc}"); print(out[:2000])
    if not os.path.exists(pin):
        if os.environ.get("PIN_INIT") == "1":
            open(pin, "w").write(out); print("[7] statement pin: CREATED (PIN_INIT=1)")
        else:
            fail("statement pin missing")
    if os.path.exists(pin):
        pinned = open(pin).read()
        same = pinned == out
        print(f"[7] statement pin: {'IDENTICAL' if same else 'DIFF'} ({out.count(chr(10))} lines)")
        if not same:
            fail("statement pin diff")
        old = "CoverCheck class2 (13 / 50)"
        if old in pinned:
            caught = pinned.replace(old, "CoverCheck class2 (14 / 50)", 1) != out
            print(f"[7] statement plant (13/50 -> 14/50 in pin): {'CAUGHT' if caught else 'NOT CAUGHT'}")
            if not caught:
                fail("statement plant")
        else:
            fail("statement plant: could not be planted")

# restore
for f, b in orig.items():
    open(f, "wb").write(b)
ident = all(open(f, "rb").read() == b for f, b in orig.items())
rc, _ = build([mod(f) for f in PROD + TWINS] + ([CNS + ".Cover"] if "1" in STEPS else []))
print(f"restore build rc={rc}; files byte-identical: {ident}")
if rc != 0 or not ident:
    fail("restore")
print("VERDICT", verdict[0] if STEPS == set("12345678") else
      "PART " + "".join(sorted(STEPS)) + " " + verdict[0])
