# Induced trees and Hamiltonian paths in 2K₂-free graphs

**Pin-Chen Ye**<br>
National Taiwan University

[Repository](https://github.com/derek1403/wowii-199-2k2-free) · [Paper](paper.pdf) · [LaTeX source](paper.tex)

Theorem 1.1 proves the 2K₂-free case of Conjecture 199 of *Written on the Wall II*. Every connected 2K₂-free graph in which each induced tree has at most κ(G) + 2 vertices has a Hamiltonian path.

## Get the sources

```sh
git clone https://github.com/derek1403/wowii-199-2k2-free.git
cd wowii-199-2k2-free
```

If you downloaded the ZIP, start in its extracted root instead. From that directory, run `sha256sum -c SHA256SUMS` to check the archived files.

## Reproduce the proof

Install elan. The project pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Fetch the precompiled Mathlib cache before building. The first run needs internet access.

```sh
cd lean
lake exe cache get
lake build
lake env lean W199/Audit.lean
cd ..
```

The [audit](lean/W199/Audit.lean) checks 15 declarations. The expected axiom set consists of `propext`, `Classical.choice` and `Quot.sound`. The finite verification uses `decide +kernel` and is independent of Python.

## Formalization scope

| Result | Declaration and source |
|---|---|
| Theorem 1.1 | [W199.induced_tree](lean/W199/Final.lean) |
| Theorem 1.2 | [W199.classD_traceable](lean/W199/Trace.lean) |
| Lemma 2.2 | [W199.reduction](lean/W199/Statements.lean) |
| Theorem 3.1 | [W199.joinOn and its alternating specialization W199.join](lean/W199/Join/Main.lean) |
| Theorem 4.1 | [W199.split_endpoint](lean/W199/Statements.lean) |
| Computational Fact 6.3 | [W199.tuple_small'](lean/W199/Split/Finite.lean) |
| Proposition 7.2 | [W199.positive_surplus](lean/W199/Main.lean) |
| Proposition A.2 | [W199.small_case](lean/W199/Trace/Small.lean) |

Under strict Hall, `positive_surplus` gives both ends in K for c ≥ 3. For c = 1, 2, `small_case` proves traceability. Proposition A.3 and the small-parameter part of Corollary 8.1 have paper proofs only.

## Compile the manuscript

Run both commands from the repository root to resolve cross-references.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

## Independent numerical check

Use Python 3.8 or later from the repository root. The script has no external dependencies.

```sh
python verify_fstar_split.py
```

Expected output for Appendix B and Computational Fact 6.3

```text
3 <= c <= 31: 272 before the exceptional case, 272 excluded by Lemma 6.2 (Section 6), 0 survivors
```

## Complete module list

All Lean paths below are relative to the repository root.

### lean

- [W199.lean](lean/W199.lean)

### lean/W199

- [Audit.lean](lean/W199/Audit.lean)
- [Basic.lean](lean/W199/Basic.lean)
- [Completion.lean](lean/W199/Completion.lean)
- [Defs.lean](lean/W199/Defs.lean)
- [Final.lean](lean/W199/Final.lean)
- [Main.lean](lean/W199/Main.lean)
- [Reduction.lean](lean/W199/Reduction.lean)
- [Statements.lean](lean/W199/Statements.lean)
- [Trace.lean](lean/W199/Trace.lean)

### lean/W199/Join

- [Attach.lean](lean/W199/Join/Attach.lean)
- [Clean.lean](lean/W199/Join/Clean.lean)
- [Cover.lean](lean/W199/Join/Cover.lean)
- [Cut.lean](lean/W199/Join/Cut.lean)
- [Cycle.lean](lean/W199/Join/Cycle.lean)
- [Engine.lean](lean/W199/Join/Engine.lean)
- [Finish.lean](lean/W199/Join/Finish.lean)
- [Grow.lean](lean/W199/Join/Grow.lean)
- [Grow2.lean](lean/W199/Join/Grow2.lean)
- [Main.lean](lean/W199/Join/Main.lean)
- [Pieces.lean](lean/W199/Join/Pieces.lean)
- [Pivot.lean](lean/W199/Join/Pivot.lean)
- [Prelim.lean](lean/W199/Join/Prelim.lean)
- [Sep.lean](lean/W199/Join/Sep.lean)

### lean/W199/Split

- [ALower.lean](lean/W199/Split/ALower.lean)
- [Alt.lean](lean/W199/Split/Alt.lean)
- [Bal.lean](lean/W199/Split/Bal.lean)
- [BalBase.lean](lean/W199/Split/BalBase.lean)
- [BalClosure.lean](lean/W199/Split/BalClosure.lean)
- [BalOrbit.lean](lean/W199/Split/BalOrbit.lean)
- [Base.lean](lean/W199/Split/Base.lean)
- [BaseBeta.lean](lean/W199/Split/BaseBeta.lean)
- [BaseGreedy.lean](lean/W199/Split/BaseGreedy.lean)
- [BaseRange.lean](lean/W199/Split/BaseRange.lean)
- [BaseSeg.lean](lean/W199/Split/BaseSeg.lean)
- [Blocks.lean](lean/W199/Split/Blocks.lean)
- [Bridge.lean](lean/W199/Split/Bridge.lean)
- [Closure.lean](lean/W199/Split/Closure.lean)
- [Counts.lean](lean/W199/Split/Counts.lean)
- [Dist.lean](lean/W199/Split/Dist.lean)
- [Ends.lean](lean/W199/Split/Ends.lean)
- [Except.lean](lean/W199/Split/Except.lean)
- [Exchange.lean](lean/W199/Split/Exchange.lean)
- [Finite.lean](lean/W199/Split/Finite.lean)
- [Forest.lean](lean/W199/Split/Forest.lean)
- [Initial.lean](lean/W199/Split/Initial.lean)
- [Large.lean](lean/W199/Split/Large.lean)
- [Neg.lean](lean/W199/Split/Neg.lean)
- [Numeric.lean](lean/W199/Split/Numeric.lean)
- [Theorem.lean](lean/W199/Split/Theorem.lean)
- [Tuple.lean](lean/W199/Split/Tuple.lean)

### lean/W199/Trace

- [EqCycle.lean](lean/W199/Trace/EqCycle.lean)
- [Equality.lean](lean/W199/Trace/Equality.lean)
- [Small.lean](lean/W199/Trace/Small.lean)
- [SmallBase.lean](lean/W199/Trace/SmallBase.lean)
- [SmallHub.lean](lean/W199/Trace/SmallHub.lean)
- [SmallTwoA.lean](lean/W199/Trace/SmallTwoA.lean)
- [SmallTwoB.lean](lean/W199/Trace/SmallTwoB.lean)
- [SmallTwoC.lean](lean/W199/Trace/SmallTwoC.lean)

## License

The code in this repository, namely the `lean/` directory and `verify_fstar_split.py`, is released under the Apache License 2.0. See [LICENSE](LICENSE).

The manuscript (`paper.tex` and `paper.pdf`) is © Pin-Chen Ye. All rights reserved for the manuscript.
