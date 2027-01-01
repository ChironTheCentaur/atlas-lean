"""Done-records of the 28-20 cells without one project-folder file per cell (the folder has a file-count cap).

A finished cell leaves its module tarball and its done-record (JSON) in a local OUTBOX
($R2820_WORK/outbox). flush() packs the outbox into ONE tar in ROOT/batches/, checks that the tar lists
exactly the outbox files and that every member reads back, then appends the done-records to this writer's
ledger ROOT/ledger/<writer>.jsonl and only then deletes the outbox copies. A restart that loses the local
disk loses at most the cells since the last flush (flush runs when the oldest outbox file is 45 min old, and
at the end of every unit), which the next run rebuilds.
is_done() = legacy ROOT/cells/<F>/<T>/<cid>.done, or a ledger line, or a done-record in the local outbox."""
import os, json, glob, time, uuid, subprocess, tarfile

ROOT = os.environ.get('R2820_ROOT', '/mnt/project-files/board-1215-sidework/BB7-rootb/c2820')
WORK = os.environ.get('R2820_WORK', '/home/user/w')
OUT = WORK + '/outbox'
os.makedirs(OUT, exist_ok=True)
# one ledger file per writer: a random id kept in WORK (hostnames repeat across containers)
_idf = WORK + '/.writer_id'
if not os.path.exists(_idf):
    open(_idf, 'w').write('%s_%s' % (os.path.basename(WORK.rstrip('/')), uuid.uuid4().hex[:10]))
WRITER = open(_idf).read().strip()
os.makedirs(ROOT + '/ledger', exist_ok=True)
os.makedirs(ROOT + '/batches', exist_ok=True)


def key(F, T, cid):
    return '%s__%s__%s' % (F, T, cid)


def done_set():
    s = set()
    for lf in glob.glob(ROOT + '/ledger/*.jsonl'):
        for line in open(lf):
            line = line.strip()
            if line:
                try:
                    r = json.loads(line)
                    s.add(key(r['file'], r['type'], r['cid']))
                except Exception:
                    pass
    for f in glob.glob(OUT + '/*.done'):
        s.add(os.path.basename(f)[:-5])
    return s


def is_done(F, T, cid, ds=None):
    if os.path.exists('%s/cells/%s/%s/%s.done' % (ROOT, F, T, cid)):
        return True
    return key(F, T, cid) in (ds if ds is not None else done_set())


def put(F, T, cid, rec, tgz):
    """Move a finished cell's tarball into the outbox and write its done-record (record last)."""
    k = key(F, T, cid)
    os.replace(tgz, '%s/%s.tgz' % (OUT, k)) if os.path.dirname(os.path.abspath(tgz)) == OUT else \
        subprocess.run(['mv', tgz, '%s/%s.tgz' % (OUT, k)], check=True)
    rec = dict(rec, file=F, type=T, cid=cid)
    json.dump(rec, open('%s/%s.done.part' % (OUT, k), 'w'))
    os.replace('%s/%s.done.part' % (OUT, k), '%s/%s.done' % (OUT, k))


def flush(force=False, age=45 * 60):
    import fcntl
    with open(OUT + '/.flush.lock', 'a') as lk:  # one flusher per outbox (cell_driver and flusher.py)
        fcntl.flock(lk, fcntl.LOCK_EX)
        return _flush(force, age)


def _flush(force, age):
    dones = sorted(glob.glob(OUT + '/*.done'))
    if not dones:
        return 0
    if not force and time.time() - min(os.path.getmtime(f) for f in dones) < age:
        return 0
    names = []
    for d in dones:
        k = os.path.basename(d)[:-5]
        if os.path.exists('%s/%s.tgz' % (OUT, k)):
            names += [k + '.tgz', k + '.done']
    if not names:
        return 0
    bt = '%s/batches/b_%s_%d.tar' % (ROOT, WRITER, int(time.time()))
    subprocess.run(['tar', 'cf', bt + '.part', '-C', OUT] + names, check=True)
    # read back: the member list must equal what we packed, and every member must read in full
    with tarfile.open(bt + '.part') as tf:
        mem = sorted(m.name for m in tf.getmembers())
        assert mem == sorted(names), 'batch tar lists %d members, packed %d' % (len(mem), len(names))
        for m in tf.getmembers():
            data = tf.extractfile(m).read()
            assert data == open('%s/%s' % (OUT, m.name), 'rb').read(), 'member %s differs' % m.name
    os.replace(bt + '.part', bt)
    lf = '%s/ledger/%s.jsonl' % (ROOT, WRITER)
    with open(lf, 'a') as fh:
        for n in names:
            if n.endswith('.done'):
                r = json.load(open('%s/%s' % (OUT, n)))
                r['batch'] = os.path.basename(bt)
                fh.write(json.dumps(r) + '\n')
        fh.flush(); os.fsync(fh.fileno())
    for n in names:
        os.remove('%s/%s' % (OUT, n))
    return len(names) // 2
