# drat-tools

Checkers for DRAT refutations and a fuzzer to test DRAT checkers all in one Haskell package.

| Program | What it does |
|---|---|
| `drat-checker` | tuned forward DRAT checker with two watched literals |
| `drat-verified` | DRAT checker extracted from a Rocq proof of soundness |
| `drat-fuzzer` | compares DRAT checkers on mutated proofs of random formulas |

## Build and test

```
cabal build all
cabal test
cabal run drat-checker -- FORMULA.cnf PROOF.drat
cabal run drat-verified -- FORMULA.cnf PROOF.drat
cabal run drat-fuzzer -- --cases 100 --seed 1
```

The formula is a DIMACS CNF file. The first literal of an added clause is its RAT pivot. Both checkers exit with 0
(`s VERIFIED`), 1 (`s NOT VERIFIED`) or 2 (usage or parse error).

## drat-checker

An added clause is accepted if it is an AT with respect to the current formula, or RAT upon its first literal. A
deletion removes one copy of the clause. The proof is accepted as soon as unit propagation refutes the formula. Units
derived at the top level stay true when a clause is deleted.

## drat-verified

`rocq/DRATChecker.v` defines the checker `check_a_rat_refutation` and proves `check_rat_implies_unsat` (if the
checker accepts a formula and a proof then the formula is unsatisfiable). The only axiom is excluded middle
(`Classical_Prop.classic`). `rocq/extract.sh` extracts the checker to `src/DRAT/Verified/Extracted.hs`. A deletion
removes every copy of the clause and the proof must then add the empty clause. The checker works on lists and is
intended for small proofs.

## drat-fuzzer

`fuzzer/fuzzer.conf` names the solver, the references and the checkers under test. The problems go into
`fuzz-problems/`. A differential test of both checkers against the Python reference checker
`test/differential/drat_oracle.py`:

```
python3 -I test/differential/run_drat.py --tuned "$(cabal list-bin drat-checker)" \
    --verified "$(cabal list-bin drat-verified)" 1000 1
```

## License

MIT, see `LICENSE`.

## Reference

Walter Forkel, Tobias Philipp, Adrian Rebola-Pardo and Elias Werner. *Fuzzing and Verifying RAT Refutations with
Deletion Information.* FLAIRS 2017, pp. 190–193. <https://aaai.org/papers/190-flairs-2017-15492/>
([BibTeX](https://dblp.org/rec/conf/flairs/ForkelPRW17.bib))
