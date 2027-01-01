"""install_c241.py : install c241's VM results (cell sources + replay build outputs) into an atlas-lean tree.
git, tar and sha256 only: it never runs Lean or Lake.

  python3 -I install_c241.py --atl ATL --save SAVEDIR [--replay REPLAYDIR] [--src-dest DIR] [--build-dest DIR]
                             [--pairs "<slice> <T>,..."] [--dry-run]

ATL        an atlas-lean checkout (read only here) containing the c241 kit: T2d/Certs.lean `Triples241`, the cut
           tables Ladder/Cut/P2_<slice>/C000.lean, C001.lean, and scripts/jaswal_ladder/wire/wire_cut.py.
SAVEDIR    the cell save tars from the bucket <BKT>/save/: any of P2_<slice>_<T>.tar, P2_<slice>_<T>_s<k>.tar
           (run_c241.sh writes the first form, 60d's bigside.sh the second). Each holds <cid>.done + mods/<cid>.tgz.
REPLAYDIR  the replay parts + SHA256SUMS (a tar, or tar.zst / tar.gz, split into parts; joined in name order).
--src-dest where the cell sources go (default ATL; for an overlay give the merged view or the upper dir).
--build-dest where lib/lean/... and ir/... go (default ATL/.lake/build).
--pairs    restrict the census to these pairs (test knob; default all 48 from Triples241).
--dry-run  every check and the size report, nothing written.
--verify   VERIFY-ONLY, for trees mounted read-only (squash images): extracts and writes nothing. --save may hold
           the tars or directories (mounted images of a save tar: <cid>.done + mods/<cid>.tgz), named like the tars with
           or without `.tar`. The cell sources must already be at --src-dest: every .done module present with its sha256,
           and no extra K*.lean in a census pair's P2_<slice>/ directory. Replay: SHA256SUMS parts are checked if present
           in --replay (else reported as not present: checked while streaming); FILES.SHA256SUMS in --replay is REQUIRED
           and checked against --build-dest (give the mounted replay image's root, the one holding lib/ and ir/):
           every listed file present with its sha256, and no file under its lib/lean and ir that the list does not name.
           Result line: `VERIFY RESULT: PASS` or `VERIFY RESULT: REFUSED`.

Refuses (exit 1, nothing written) on any of:
  a save tar that tar cannot read to the end; a tar name that is not of the forms above;
  a cell whose module files differ from its .done `sha` record (set of names, and every sha256);
  one cid appearing twice with different records or bytes;
  census: for any pair, the set of finished cells != the set of cells of table C<T> (leaf/field records are ignored);
  SHA256SUMS: a listed file missing or wrong, or a part present but not listed;
  a replay member outside lib/lean/ or ir/, absolute, with `..`, or not a regular file or directory;
  a destination file that already exists with different bytes (equal bytes are skipped).
Prints sizes: save tar bytes, cell source bytes, replay part bytes, replay unpacked bytes.
"""
import argparse, glob, hashlib, io, os, re, subprocess, sys, tarfile

ap = argparse.ArgumentParser()
ap.add_argument('--atl', required=True); ap.add_argument('--save', required=True); ap.add_argument('--replay')
ap.add_argument('--src-dest'); ap.add_argument('--build-dest'); ap.add_argument('--pairs'); ap.add_argument('--dry-run', action='store_true')
ap.add_argument('--verify', action='store_true')
a = ap.parse_args()
ATL = os.path.abspath(a.atl); SRCD = os.path.abspath(a.src_dest or ATL); BLD = os.path.abspath(a.build_dest or os.path.join(ATL, '.lake/build'))
M = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs'
errs = []
def bad(msg):
    errs.append(msg); print('REFUSE', msg)
sha = lambda b: hashlib.sha256(b).hexdigest()

# slices and pairs, from the file (never typed)
certs = open(os.path.join(ATL, M, 'T2d/Certs.lean')).read()
blk = certs[certs.index('def Triples241 : Prop :='):]; blk = blk[:blk.index('\n\n')]
SL = re.findall(r'FP2_([0-9_]+)\.TriplesOK', blk)
if len(SL) != 24: print('FATAL slices', len(SL)); sys.exit(1)
PAIRS = [(s, t) for s in SL for t in ('000', '001')]
if a.pairs: PAIRS = [tuple(p.split()) for p in a.pairs.split(',')]
sys.path.insert(0, os.path.join(ATL, 'scripts/jaswal_ladder/wire')); os.chdir(ATL); import wire_cut

# 1. save tars
TN = re.compile(r'^P2_([0-9_]+?)_(000|001)(?:_s\d+)?\.tar$')
cells = {}  # cid key (F, cid) -> (done bytes, {name: bytes})
tar_bytes = 0
TN2 = re.compile(r'^P2_([0-9_]+?)_(000|001)(?:_s\d+)?(?:\.tar)?$')
tars = sorted(glob.glob(os.path.join(a.save, '*.tar')) + ([d for d in glob.glob(os.path.join(a.save, '*')) if os.path.isdir(d)] if a.verify else []))
if not tars: bad('no save tars in %s' % a.save)
for tp in tars:
    m = (TN2 if os.path.isdir(tp) else TN).match(os.path.basename(tp))
    if not m: bad('tar name %s' % os.path.basename(tp)); continue
    F = 'P2_' + m.group(1); T = m.group(2); tar_bytes += os.path.getsize(tp) if os.path.isfile(tp) else 0
    if m.group(1) not in SL: bad('%s: slice not in Triples241' % os.path.basename(tp)); continue
    if os.path.isdir(tp):   # a mounted image of a save tar
        mem = {}
        for root, dirs, fs in os.walk(tp):
            for f in fs:
                q = os.path.join(root, f); mem[os.path.relpath(q, tp)] = open(q, 'rb').read()
        names = set(mem)
        ok = {n for n in names if re.match(r'^T(000|001)_\w+\.done$', n) or re.match(r'^mods/T(000|001)_\w+\.tgz$', n)}
        if names - ok: bad('%s: unexpected files %s' % (os.path.basename(tp), sorted(names - ok)[:3]))
    else:
      try:
        with tarfile.open(tp, 'r:') as tf:
            mem = {}
            for ti in tf:
                if not ti.isfile(): bad('%s: non-file member %s' % (os.path.basename(tp), ti.name)); continue
                data = tf.extractfile(ti).read()
                if ti.name in mem and mem[ti.name] != data: bad('%s: member %s appended twice with different bytes' % (os.path.basename(tp), ti.name))
                mem[ti.name] = data
      except Exception as e:
        bad('%s unreadable to the end: %s' % (os.path.basename(tp), e)); continue
    for name, data in mem.items():
        dm = re.match(r'^(T(000|001)_\w+)\.done$', name)
        if not dm: continue
        cid = dm.group(1)
        if dm.group(2) != T: bad('%s: cell %s of the other type' % (os.path.basename(tp), cid)); continue
        tgz = mem.get('mods/%s.tgz' % cid)
        if tgz is None: bad('%s: %s has no mods/%s.tgz' % (os.path.basename(tp), cid, cid)); continue
        files = {}
        try:
            with tarfile.open(fileobj=io.BytesIO(tgz), mode='r:gz') as z:
                for zi in z:
                    if not zi.isfile() or '/' in zi.name or not re.match(r'^K\w+\.lean$', zi.name):
                        bad('%s %s: bad module member %r' % (F, cid, zi.name)); continue
                    files[zi.name] = z.extractfile(zi).read()
        except Exception as e:
            bad('%s %s: tgz unreadable: %s' % (F, cid, e)); continue
        rec = __import__('json').loads(data)
        if rec.get('cid') != cid: bad('%s %s: record names %s' % (F, cid, rec.get('cid')))
        want = rec.get('sha', {})
        if set(want) != set(files): bad('%s %s: module set differs from record (missing %s, extra %s)' % (F, cid, sorted(set(want) - set(files))[:3], sorted(set(files) - set(want))[:3]))
        for n, b in files.items():
            if n in want and want[n] != sha(b): bad('%s %s: %s sha256 %s != record %s' % (F, cid, n, sha(b)[:12], want[n][:12]))
        k = (F, T, cid)
        if k in cells and (cells[k][0] != data or cells[k][1] != files): bad('%s %s: in two tars with different bytes' % (F, cid))
        cells[k] = (data, files)

# 2. census by set, per pair
ncells = 0
for s, T in PAIRS:
    F = 'P2_' + s
    want = {'T%s_%s_c%s' % (T, n[1:], c.rsplit('_', 1)[1]) for n, _, cs in wire_cut.table(F, T) for c in cs}
    have = {c for (f, t, c) in cells if f == F and t == T and not re.search(r'_(leaf|field)$', c)}
    ncells += len(want)
    if want != have: bad('census %s %s: table %d done %d missing %s extra %s' % (F, T, len(want), len(have), sorted(want - have)[:3], sorted(have - want)[:3]))
extra = {(f, t) for (f, t, c) in cells} - {('P2_' + s, t) for s, t in PAIRS}
if extra: bad('cells of pairs outside the census: %s' % sorted(extra)[:3])
src_bytes = sum(len(b) for (_, fs) in cells.values() for b in fs.values())
print('CENSUS pairs %d cells-in-tables %d cells-found %d modules %d' % (len(PAIRS), ncells, len({k for k in cells if not re.search(r'_(leaf|field)$', k[2])}), sum(len(fs) for _, fs in cells.values())))

# 3. replay parts
rep_part_bytes = rep_unpacked = 0; rep_members = []
if a.replay:
    sums = {}
    for l in (open(os.path.join(a.replay, 'SHA256SUMS')) if os.path.isfile(os.path.join(a.replay, 'SHA256SUMS')) or not a.verify else []):
        if l.strip():
            h, n = l.split(None, 1); sums[n.strip().lstrip('*')] = h
    present = {f for f in os.listdir(a.replay) if f not in ('SHA256SUMS', 'FILES.SHA256SUMS') and os.path.isfile(os.path.join(a.replay, f))}
    fsums = None   # optional per-file list (pack_c241.sh writes one): every member's sha256, compared as a set
    if os.path.isfile(os.path.join(a.replay, 'FILES.SHA256SUMS')):
        fsums = {}
        for l in open(os.path.join(a.replay, 'FILES.SHA256SUMS')):
            if l.strip():
                h, n = l.split(None, 1); n = n.strip().lstrip('*')
                for pre in ('./', '.lake/build/'):
                    if n.startswith(pre): n = n[len(pre):]
                fsums[n] = h
    seen = {}
    if a.verify and fsums is None: bad('verify: %s/FILES.SHA256SUMS is required' % a.replay)
    if a.verify and not sums:
        if present: bad('replay: parts present but no SHA256SUMS')
        else: print('replay parts: not present here (checked while streaming)')
    if present != set(sums): bad('replay: files %s not listed, listed %s missing' % (sorted(present - set(sums))[:3], sorted(set(sums) - present)[:3]))
    for n, h in sorted(sums.items()):
        p = os.path.join(a.replay, n)
        if not os.path.isfile(p): continue
        d = hashlib.sha256()
        with open(p, 'rb') as f:
            for ch in iter(lambda: f.read(1 << 20), b''): d.update(ch)
        rep_part_bytes += os.path.getsize(p)
        if d.hexdigest() != h: bad('replay: %s sha256 mismatch' % n)
    parts = sorted(n for n in sums if os.path.isfile(os.path.join(a.replay, n)))
    def stream():
        cat = subprocess.Popen(['cat'] + [os.path.join(a.replay, n) for n in parts], stdout=subprocess.PIPE)
        head = cat.stdout.peek(4)[:4] if hasattr(cat.stdout, 'peek') else b''
        if head.startswith(b'\x28\xb5\x2f\xfd'):
            z = subprocess.Popen(['zstd', '-dc'], stdin=cat.stdout, stdout=subprocess.PIPE); return tarfile.open(fileobj=z.stdout, mode='r|')
        return tarfile.open(fileobj=cat.stdout, mode='r|*')
    if parts and not errs and not a.verify:
        try:
            tf = stream()
            for ti in tf:
                n = ti.name[2:] if ti.name.startswith('./') else ti.name
                if ti.isdir(): continue
                if not ti.isfile() or n.startswith('/') or '..' in n.split('/') or not (n.startswith('lib/lean/') or n.startswith('ir/')):
                    bad('replay member %r' % ti.name); continue
                rep_unpacked += ti.size; rep_members.append(n)
                data = tf.extractfile(ti).read(); seen[n] = sha(data)
                dst = os.path.join(BLD, n)
                if os.path.exists(dst) and open(dst, 'rb').read() != data: bad('destination %s exists with different bytes' % dst)
        except Exception as e:
            bad('replay stream unreadable: %s' % e)
        if fsums is not None and not errs:
            if set(fsums) != set(seen): bad('replay: FILES.SHA256SUMS names differ from the pack (missing %s, extra %s)' % (sorted(set(fsums) - set(seen))[:3], sorted(set(seen) - set(fsums))[:3]))
            for n in set(fsums) & set(seen):
                if fsums[n] != seen[n]: bad('replay: %s sha256 differs from FILES.SHA256SUMS' % n)

print('SIZES save_tars %d B, cell_sources %d B, replay_parts %d B, replay_unpacked %d B (%d files)' % (tar_bytes, src_bytes, rep_part_bytes, rep_unpacked, len(rep_members)))

if a.verify:
    nsrc = 0
    for (F, T, cid), (_, files) in sorted(cells.items()):
        for n, b in files.items():
            dst = os.path.join(SRCD, M, 'Ladder/Cut', F, n); nsrc += 1
            if not os.path.isfile(dst): bad('verify: source %s missing' % dst)
            elif sha(open(dst, 'rb').read()) != sha(b): bad('verify: source %s differs from its .done' % dst)
    want_src = {n for (F, T, cid), (_, fs) in cells.items() for n in fs}
    for s_, T in PAIRS:
        d = os.path.join(SRCD, M, 'Ladder/Cut', 'P2_' + s_)
        for f in (os.listdir(d) if os.path.isdir(d) else []):
            if re.match(r'^K%s_\w+\.lean$' % T, f) and f not in want_src: bad('verify: extra cell source %s' % os.path.join(d, f))
    nrep = 0
    if fsums is not None:
        have = set()
        for sub in ('lib/lean', 'ir'):
            for root, dirs, fs in os.walk(os.path.join(BLD, sub)):
                for f in fs: have.add(os.path.relpath(os.path.join(root, f), BLD))
        for n in sorted(set(fsums) - have): bad('verify: replay file %s missing' % n)
        for n in sorted(have - set(fsums)): bad('verify: extra replay file %s (not in FILES.SHA256SUMS)' % n)
        for n in sorted(set(fsums) & have):
            d = hashlib.sha256()
            with open(os.path.join(BLD, n), 'rb') as f:
                for ch in iter(lambda: f.read(1 << 20), b''): d.update(ch)
            nrep += 1
            if d.hexdigest() != fsums[n]: bad('verify: replay file %s differs from FILES.SHA256SUMS' % n)
    if errs: print('VERIFY RESULT: REFUSED (%d problems)' % len(errs)); sys.exit(1)
    print('VERIFY RESULT: PASS %d cell sources under %s, %d replay files under %s; nothing written' % (nsrc, SRCD, nrep, BLD)); sys.exit(0)
# 4. destinations: existing files must be equal
plan = []
for (F, T, cid), (_, files) in sorted(cells.items()):
    for n, b in files.items():
        dst = os.path.join(SRCD, M, 'Ladder/Cut', F, n)
        if os.path.exists(dst):
            if open(dst, 'rb').read() != b: bad('destination %s exists with different bytes' % dst)
        else: plan.append((dst, b))
if errs:
    print('INSTALL RESULT: REFUSED (%d problems), nothing written' % len(errs)); sys.exit(1)
if a.dry_run:
    print('DRY RUN OK: would write %d source files, %d replay files; nothing written' % (len(plan), len(rep_members))); sys.exit(0)
for dst, b in plan:
    os.makedirs(os.path.dirname(dst), exist_ok=True); open(dst, 'wb').write(b)
nrep = 0
if rep_members:
    tf = stream()
    for ti in tf:
        n = ti.name[2:] if ti.name.startswith('./') else ti.name
        if not ti.isfile(): continue
        dst = os.path.join(BLD, n)
        data = tf.extractfile(ti).read()
        if os.path.exists(dst): continue   # equal bytes (checked above)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst + '.part-install', 'wb') as f: f.write(data)
        os.replace(dst + '.part-install', dst); nrep += 1
print('INSTALL RESULT: PASS wrote %d source files under %s, %d replay files under %s' % (len(plan), SRCD, nrep, BLD))
