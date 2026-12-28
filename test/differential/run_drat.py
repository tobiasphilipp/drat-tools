"""Differential test of the DRAT checkers against the reference checkers in drat_oracle.py and drat-trim.

usage: python3 -I test/differential/run_drat.py [options] [CASES] [SEED]

  --tuned BINARY      drat-checker (compared with the operational oracle, verdict and proof line)
  --verified BINARY   drat-verified (compared with the specified oracle, verdict)
  --plain BINARY      any DRAT checker that prints only an s line (compared with the operational oracle, verdict)
  --drat-trim BINARY  drat-trim, run with -f (forward mode); its verdicts are compared with the operational oracle
  --keep DIR          write every disagreement and every accepted satisfiable formula to DIR

Cases come from four sources:
  solver    an unsatisfiable random formula and the DRAT proof of CaDiCaL (cadical --no-binary);
  drop      the same, with one clause of the formula dropped (often satisfiable);
  walk      a random walk of oracle-checked steps: resolvents, RAT clauses on fresh or existing
            literals, deletions, random clauses, on random (mostly satisfiable) formulas;
  mutant    one of the above with one mutation (line dropped, deletion dropped, sign flipped, lines swapped,
            pivot moved, literal added or removed, proof truncated before the empty clause or anywhere).

Every formula accepted by any checker is checked for unsatisfiability by brute force.
"""

import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import drat_oracle  # noqa: E402

TIMEOUT_SECONDS = 60

LINE_VERDICT = [
    (re.compile(r'^c after line (\d+) the formula'), lambda g: ('accept', int(g[0]))),
    (re.compile(r'^c the formula is refuted'), lambda g: ('accept', 0)),
    (re.compile(r'^c line (\d+)'), lambda g: ('reject', int(g[0]))),
    (re.compile(r'^c the proof ends'), lambda g: ('reject', 'end')),
]


def drat_text(steps):
    return ''.join(('d ' if op == 'd' else '') + ' '.join(map(str, list(lits) + [0])) + '\n' for (op, lits) in steps)


def run_checker(argv, with_line):
    try:
        r = subprocess.run(argv, capture_output=True, text=True, timeout=TIMEOUT_SECONDS)
    except subprocess.TimeoutExpired:
        return ('timeout',)
    s_lines = [l for l in r.stdout.splitlines() if l.startswith('s ')]
    if s_lines in (['s VERIFIED'], ['s TRIVIAL UNSAT']):
        verdict = 'accept'
    elif s_lines in (['s NOT VERIFIED'], ['s DERIVATION']):
        verdict = 'reject'
    else:
        return ('error', r.returncode, (r.stdout + r.stderr)[-300:])
    if not with_line:
        return (verdict,)
    assert r.returncode == (0 if verdict == 'accept' else 1), (argv, r.returncode, r.stdout)
    for line in r.stdout.splitlines():
        for rx, mk in LINE_VERDICT:
            mt = rx.match(line)
            if mt:
                found = mk(mt.groups())
                assert found[0] == verdict, r.stdout
                return found
    raise AssertionError('no reason line: %r' % r.stdout)


def numbered(steps):
    return [(i + 1, op, drat_oracle.dedup(lits)) for i, (op, lits) in enumerate(steps)]


def brute_force_sat(nv, clauses):
    for bits in product([False, True], repeat=nv):
        if all(any((l > 0) == bits[abs(l) - 1] for l in c) for c in clauses):
            return True
    return False


def random_formula(rng, big=False):
    nv = rng.randint(7, 11) if big else rng.randint(3, 7)
    nc = rng.randint(int(nv * 4.5), nv * 6) if big else rng.randint(nv, nv * 6)
    cls = []
    for _ in range(nc):
        k = rng.choice([1, 2, 2, 3, 3, 3]) if rng.random() < 0.15 else rng.choice([2, 3, 3])
        vs = rng.sample(range(1, nv + 1), min(k, nv))
        cls.append([v if rng.random() < 0.5 else -v for v in vs])
    return nv, cls


def cnf_text(nv, cls):
    return 'p cnf %d %d\n' % (nv, len(cls)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls)


def cadical_proof(nv, cls, tmp):
    if not shutil.which('cadical'):
        return None
    f = os.path.join(tmp, 'f.cnf')
    p = os.path.join(tmp, 'f.drat')
    open(f, 'w').write(cnf_text(nv, cls))
    subprocess.run(['cadical', '-q', '--no-binary', f, p], capture_output=True)
    lines = []
    for line in open(p):
        ws = line.split()
        if not ws:
            continue
        if ws[0] == 'd':
            lines.append(('d', [int(w) for w in ws[1:-1]]))
        else:
            lines.append(('a', [int(w) for w in ws[:-1]]))
    return lines


def walk(nv, cls, rng, length):
    """Random walk; steps are proposed and mostly kept only if the reference checker accepts them."""
    steps = []
    fresh = nv
    F = list(map(list, cls))
    U = set()
    for _ in range(length):
        r = rng.random()
        pivots = sorted({-l for l in U})
        if pivots and rng.random() < 0.25:
            v = rng.randint(1, max(nv, fresh))
            c = [rng.choice(pivots)] + ([v if rng.random() < 0.5 else -v] if rng.random() < 0.7 else [])
            step = ('a', drat_oracle.dedup(c))
        elif r < 0.1 and F:
            step = ('d', rng.choice(F))
        elif r < 0.45 and len(F) >= 2:
            a, b = rng.sample(F, 2)
            piv = [l for l in a if -l in b]
            if piv:
                l = piv[0]
                res = [x for x in a if x != l] + [x for x in b if x != -l and x not in a]
            else:
                res = list(a)
            if rng.random() < 0.3 and len(res) > 1:
                res = res[:-1]
            rng.shuffle(res)
            step = ('a', res)
        elif r < 0.7:
            if rng.random() < 0.5:
                fresh += 1
                x = fresh if rng.random() < 0.5 else -fresh
                base = rng.choice(F) if F else [1]
                c = [x] + rng.sample(base, min(len(base), rng.randint(1, 2)))
            else:
                v = rng.randint(1, max(nv, fresh))
                l = v if rng.random() < 0.5 else -v
                c = [l] + [w if rng.random() < 0.5 else -w for w in rng.sample(range(1, max(nv, fresh) + 1), 1)
                           if w != v]
            step = ('a', c)
        elif r < 0.95:
            vs = rng.sample(range(1, nv + 1), rng.randint(1, min(2, nv)))
            step = ('a', [v if rng.random() < 0.5 else -v for v in vs])
        else:
            step = ('a', [])
        trial = steps + [step]
        U = set()
        res = drat_oracle.check(cls, numbered(trial), units=U)
        if res[0] == 'reject' and res[1] != 'end' and rng.random() < 0.9:
            continue
        steps = trial
        if step[0] == 'a':
            F.append(step[1])
        elif step[1] in F:
            F.remove(step[1])
        if res[0] == 'accept' or (res[0] == 'reject' and res[1] != 'end'):
            break
    return steps


def mutate(steps, nv, rng):
    """One random mutation of a DRAT proof given as [(op, literals)]."""
    steps = [(op, list(lits)) for (op, lits) in steps]
    if not steps:
        return steps, 'none'
    adds = [i for i, (op, _) in enumerate(steps) if op == 'a']
    dels = [i for i, (op, _) in enumerate(steps) if op == 'd']
    nonempty = [i for i, (_, lits) in enumerate(steps) if lits]
    kind = rng.choice(['drop', 'drop-deletion', 'negate', 'swap', 'pivot', 'add-literal', 'remove-literal',
                       'truncate-before-empty', 'truncate'])
    if kind == 'drop-deletion' and dels:
        del steps[rng.choice(dels)]
    elif kind == 'negate' and nonempty:
        i = rng.choice(nonempty)
        k = rng.randrange(len(steps[i][1]))
        steps[i][1][k] = -steps[i][1][k]
    elif kind == 'swap' and len(adds) > 1:
        i, k = rng.sample(adds, 2)
        steps[i], steps[k] = steps[k], steps[i]
    elif kind == 'pivot' and [i for i in adds if len(steps[i][1]) > 1]:
        i = rng.choice([i for i in adds if len(steps[i][1]) > 1])
        lits = steps[i][1]
        k = rng.randrange(1, len(lits))
        lits[0], lits[k] = lits[k], lits[0]
    elif kind == 'add-literal' and adds:
        i = rng.choice(adds)
        v = rng.randint(1, nv + 1)
        steps[i][1].append(v if rng.random() < 0.5 else -v)
    elif kind == 'remove-literal' and nonempty:
        i = rng.choice(nonempty)
        del steps[i][1][rng.randrange(len(steps[i][1]))]
    elif kind == 'truncate-before-empty' and [i for i in adds if not steps[i][1]]:
        i = min(i for i in adds if not steps[i][1])
        steps = steps[:max(0, i - rng.randint(0, 2))]
    elif kind == 'truncate':
        steps = steps[:rng.randrange(len(steps))]
    else:
        del steps[rng.randrange(len(steps))]
        kind = 'drop'
    return steps, kind


def make_case(rng, tmp):
    source = rng.choice(['solver', 'solver', 'drop', 'walk', 'walk'])
    if source in ('solver', 'drop') and shutil.which('cadical'):
        for _ in range(50):
            nv, cls = random_formula(rng, big=True)
            if not brute_force_sat(nv, cls):
                break
        drat = cadical_proof(nv, cls, tmp)
        if source == 'drop':
            cls = list(cls)
            del cls[rng.randrange(len(cls))]
        steps = [(op, lits) for (op, lits) in drat]
    else:
        source = 'walk'
        nv, cls = random_formula(rng)
        steps = walk(nv, cls, rng, rng.randint(1, 25))
    if rng.random() < 0.5:
        steps, kind = mutate(steps, nv, rng)
        source = 'mutant-' + kind
    return source, nv, cls, steps


def parse_args(argv):
    opts = {}
    rest = []
    i = 0
    while i < len(argv):
        if argv[i] in ('--tuned', '--verified', '--plain', '--drat-trim', '--keep'):
            opts[argv[i][2:]] = argv[i + 1]
            i += 2
        else:
            rest.append(argv[i])
            i += 1
    cases = int(rest[0]) if rest else 1000
    seed = int(rest[1]) if len(rest) > 1 else 1
    return opts, cases, seed


def main():
    opts, cases, seed = parse_args(sys.argv[1:])
    if not any(k in opts for k in ('tuned', 'verified', 'plain', 'drat-trim')):
        sys.stderr.write(__doc__)
        sys.exit(2)
    rng = random.Random(seed)
    stats = Counter()
    problems = []
    tmp = tempfile.mkdtemp(prefix='drat-diff-')
    f = os.path.join(tmp, 'case.cnf')
    p = os.path.join(tmp, 'case.drat')
    for case in range(cases):
        source, nv, cls, steps = make_case(rng, tmp)
        cnf = cnf_text(nv, cls)
        proof = drat_text(steps)
        open(f, 'w').write(cnf)
        open(p, 'w').write(proof)
        parsed = numbered(steps)
        operational = drat_oracle.check_operational(cls, parsed)
        specified = drat_oracle.check_specified(cls, parsed)
        stats['cases'] += 1
        stats['source ' + source.split('-')[0]] += 1
        stats['oracle operational: ' + operational[0]] += 1
        stats['oracle specified: ' + specified[0]] += 1
        if operational[0] != specified[0]:
            stats['oracle: operational and specified differ'] += 1
        results = {}
        if 'tuned' in opts:
            results['drat-checker'] = (run_checker([opts['tuned'], f, p], True), operational)
        if 'verified' in opts:
            results['drat-verified'] = (run_checker([opts['verified'], f, p], False), (specified[0],))
        if 'plain' in opts:
            results['plain'] = (run_checker([opts['plain'], f, p], False), (operational[0],))
        if 'drat-trim' in opts:
            results['drat-trim -f'] = (run_checker([opts['drat-trim'], f, p, '-f'], False), (operational[0],))
        accepted_by = []
        for name, (got, want) in results.items():
            stats['%s: %s' % (name, got[0])] += 1
            if got[0] == 'accept':
                accepted_by.append(name)
            if got != want:
                stats['%s: disagreements' % name] += 1
                problems.append(('disagreement', case, name, source, got, want, cnf, proof))
        satisfiable = brute_force_sat(nv, cls)
        if satisfiable:
            stats['formula satisfiable (brute force)'] += 1
        if accepted_by and satisfiable:
            for name in accepted_by:
                stats['%s: accepted satisfiable formulas' % name] += 1
            problems.append(('UNSOUND', case, ','.join(accepted_by), source, None, None, cnf, proof))
        if operational[0] == 'accept' and satisfiable:
            stats['oracle operational accepted a satisfiable formula'] += 1
    shutil.rmtree(tmp)
    for k in sorted(stats):
        print('%-66s %d' % (k, stats[k]))
    if 'keep' in opts and problems:
        os.makedirs(opts['keep'], exist_ok=True)
        for (kind, case, name, source, got, want, cnf, proof) in problems:
            stem = os.path.join(opts['keep'], 'case%05d-%s' % (case, name.split()[0]))
            open(stem + '.cnf', 'w').write(cnf)
            open(stem + '.drat', 'w').write(proof)
            open(stem + '.txt', 'w').write('%s %s %s got %s want %s\n' % (kind, name, source, got, want))
    for (kind, case, name, source, got, want, cnf, proof) in problems[:4]:
        print('--- %s case %d, %s (%s): got %s, reference %s\n%s%s' % (kind, case, name, source, got, want, cnf,
                                                                       proof[:600]))
    sys.exit(1 if problems else 0)


if __name__ == '__main__':
    main()
