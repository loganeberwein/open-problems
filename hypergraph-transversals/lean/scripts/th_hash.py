"""SHA-256 of the generated TraceHitting certificates (Hypergraph5/TH/Data/*.lean).

    python th_hash.py          check the files against th_certificates.sha256
    python th_hash.py --write  rewrite th_certificates.sha256
"""
import glob, hashlib, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(ROOT, 'scripts', 'th_certificates.sha256')

def current():
    out = []
    for path in sorted(glob.glob(os.path.join(ROOT, 'Hypergraph5', 'TH', 'Data', '*.lean'))):
        with open(path, 'rb') as f:
            digest = hashlib.sha256(f.read()).hexdigest()
        out.append('%s  Hypergraph5/TH/Data/%s\n' % (digest, os.path.basename(path)))
    return out

if __name__ == '__main__':
    now = current()
    if sys.argv[1:] == ['--write']:
        with open(MANIFEST, 'w', newline='\n') as f:
            f.writelines(now)
        print('wrote', len(now), 'hashes')
    else:
        with open(MANIFEST) as f:
            want = f.readlines()
        bad = sorted(set(want) ^ set(now))
        for line in bad:
            print(('expected ' if line in want else 'found    ') + line, end='')
        print('OK: %d files' % len(now) if not bad else 'MISMATCH')
        sys.exit(1 if bad else 0)
