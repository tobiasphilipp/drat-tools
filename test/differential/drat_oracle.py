"""Naive reference checker for DRAT refutations, in two semantics.

usage: python3 -I drat_oracle.py [--specified] FORMULA.cnf PROOF.drat

Prints "s VERIFIED" (exit 0) or "s NOT VERIFIED" (exit 1), like drat-trim. Nothing is shared with the Haskell
checkers; unit propagation is the naive fixpoint over all clauses.

operational (default)
    The semantics of drat-trim and of drat-checker: the proof is accepted as soon as unit propagation refutes the
    formula, the rest is not read. Literals that unit propagation derives at the top level stay true when the clause
    that implied them is deleted (as if they were added as unit clauses first), so deleting a unit clause has no
    effect.

--specified
    The semantics of the Rocq definition in DRATChecker.v (check_a_rat_refutation) and of drat-verified: every
    added clause must be an AT or RAT upon its first literal w.r.t. the formula before it, a deletion removes all
    copies of the clause (as a set of literals), and the proof is accepted if all additions pass and the empty
    clause is in the final formula.
"""

import sys
from collections import Counter


def dedup(lits):
    out = []
    for l in lits:
        if l not in out:
            out.append(l)
    return out


def parse_cnf(text):
    """DIMACS CNF. Returns (number of variables, [clause as a list of literals])."""
    words = []
    header = None
    for line in text.splitlines():
        ws = line.split()
        if not ws or ws[0].startswith('c'):
            continue
        if header is None:
            assert ws[0] == 'p' and ws[1] == 'cnf', 'bad header'
            header = (int(ws[2]), int(ws[3]))
            continue
        words.extend(int(w) for w in ws)
    clauses, cur = [], []
    for v in words:
        if v == 0:
            clauses.append(dedup(cur))
            cur = []
        else:
            cur.append(v)
    assert not cur, 'unterminated clause'
    return header[0], clauses


def parse_drat(text):
    """One step per line: [d] literals 0. Returns [(line, 'a' or 'd', literals)]."""
    steps = []
    for n, line in enumerate(text.splitlines(), start=1):
        ws = line.split()
        if not ws or ws[0].startswith('c'):
            continue
        op = 'a'
        if ws[0] == 'd':
            op, ws = 'd', ws[1:]
        lits = [int(w) for w in ws]
        assert lits and lits[-1] == 0 and 0 not in lits[:-1], 'line %d: bad proof line' % n
        steps.append((n, op, dedup(lits[:-1])))
    return steps


def up_closure(clauses, assumed):
    """Unit propagation from the set of literals `assumed`. Returns (conflict, set of true literals)."""
    true = set()
    for l in assumed:
        if -l in true:
            return True, true
        true.add(l)
    changed = True
    while changed:
        changed = False
        for c in clauses:
            if any(l in true for l in c):
                continue
            open_ = [l for l in c if -l not in true]
            if not open_:
                return True, true
            if len(open_) == 1:
                true.add(open_[0])
                changed = True
    return False, true


def is_at(clauses, c):
    return up_closure(clauses, [-l for l in c])[0]


def is_rat_on(clauses, c, pivot):
    if pivot not in c:
        return False
    for d in clauses:
        if -pivot in d:
            res = (frozenset(c) - {pivot}) | (d - {-pivot})
            if not is_at(clauses, res):
                return False
    return True


def check(formula, steps, units=None):
    """The operational semantics. steps [(line, 'a' or 'd', literals)]. Returns ('accept', line) with line 0 for the
    formula itself, ('reject', line) or ('reject', 'end'). `units` collects the top-level units."""
    F = Counter(frozenset(c) for c in formula)
    U = units if units is not None else set()

    def view():
        return [c for c in F if F[c] > 0] + [frozenset([u]) for u in U]

    def refuted():
        conflict, true = up_closure(view(), [])
        if not conflict:
            U.update(true)
        return conflict

    if any(len(c) == 0 for c in formula) or refuted():
        return 'accept', 0
    for (n, op, lits) in steps:
        c = frozenset(lits)
        if op == 'd':
            if F[c] > 0:
                F[c] -= 1
            continue
        cls = view()
        if not (is_at(cls, c) or (lits and is_rat_on(cls, c, lits[0]))):
            return 'reject', n
        F[c] += 1
        if refuted():
            return 'accept', n
    return 'reject', 'end'


def check_operational(formula, steps):
    """('accept', line) with line 0 for the formula itself, ('reject', line) or ('reject', 'end')."""
    return check(formula, steps)


def check_specified(formula, steps):
    """('accept', 'end'), ('reject', line) for the first failing addition, or ('reject', 'end')."""
    F = Counter(frozenset(c) for c in formula)
    for (n, op, lits) in steps:
        c = frozenset(lits)
        if op == 'd':
            F[c] = 0
            continue
        cls = [d for d in F if F[d] > 0]
        if not (is_at(cls, c) or (lits and is_rat_on(cls, c, lits[0]))):
            return 'reject', n
        F[c] += 1
    return ('accept' if F[frozenset()] > 0 else 'reject'), 'end'


def main():
    args = sys.argv[1:]
    specified = '--specified' in args
    files = [a for a in args if a != '--specified']
    if len(files) != 2:
        sys.stderr.write(__doc__)
        sys.exit(2)
    _, formula = parse_cnf(open(files[0]).read())
    steps = parse_drat(open(files[1]).read())
    verdict = (check_specified if specified else check_operational)(formula, steps)
    print('s VERIFIED' if verdict[0] == 'accept' else 's NOT VERIFIED')
    sys.exit(0 if verdict[0] == 'accept' else 1)


if __name__ == '__main__':
    main()
