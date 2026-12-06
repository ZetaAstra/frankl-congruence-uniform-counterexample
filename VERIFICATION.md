# Verification and reproduction

## The concrete model

The zero-based vertices and 58 upward cover edges are in [checks/lattice29.json](checks/lattice29.json). In the coordinate triples, the bit mask of the base subset assigns 1, 2 and 4 to a, b and c. Each of the other two coordinates is a two-bit subset mask on its active interval. The JSON sentinel −1 denotes an inactive coordinate; the Lean model uses 4 for the same sentinel.

| Vertex | 1 | 2 | 3 | 5 | 9 | 17 | 22 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Inclusive upper-filter size | 25 | 15 | 15 | 15 | 15 | 7 | 7 |

The bottom is 0. The common upper bounds of 17 and 22 are 27 and 28. Vertex 27 is covered by 28, the top.

## Written and executable evidence

* The paper constructs the lattice by four successive interval doublings of the Boolean cube and invokes Day’s characterization. It identifies all seven join-irreducibles and counts their upper filters. [Paper](paper.pdf)
* `python3 -IB checks/verify29.py` compares the complete Hasse order, direct coordinates and Day construction. It computes least congruences containing a covering pair, generates their joins and checks both principal-congruence bijections. It also reproduces the historical comparisons stated in the prior-art report. [Transcript](verification/coordinate-enumeration.txt)
* `python3 -IB checks/referee_congruences.py` reads the cover edges, reconstructs both operations and independently searches compatible partitions using forced equalities and forbidden pairs. It computes principal congruences by intersecting all solutions that contain each pair and checks the two bijections again. [Transcript](verification/hasse-enumeration.txt)
* `python3 -IB checks/verify_lean.py` runs Lean on the source files in a fresh directory and compares the axiom dependencies with the stored report. To select a local executable, add `--lean /path/to/lean`. [Axiom reports](verification/axioms.txt) · [Compilation transcript](verification/lean.txt)

## Base Lean declarations

All declarations below are in `Zeta.Segovia29`. In `lean/Segovia29.lean`, `Point` is `Fin 29` and `points` is an explicit list. The order is computed by inclusion of the displayed seven-bit masks.

| Declaration | Statement checked by the kernel |
|---|---|
| `completeEnumeration` | The list has 29 entries, no repetitions, and contains every point. |
| `displayedOrderAgrees` | Every ordered pair agrees with the explicit coordinate description. |
| `partialOrderCheck`, `latticeCheck` | The order is reflexive, transitive and antisymmetric. Each pair has the specified least upper and greatest lower bounds, and 0 is bottom. |
| `binaryIrreduciblesAgree` | The greatest-strict-predecessor test agrees with the nonbottom binary-join definition. |
| `allFilters`, `allWitnesses` | The entire table above and the exhaustive witness list [17,22]. |
| `witnessJoinIsCoatom` | The join of 17 and 22 is 27; its upper filter is [27,28], with 28 the top. |

The [workflow](.github/workflows/verify.yml) uses Ubuntu, checks the release manifest, executes both independent Python enumerations, and installs the pinned Lean 4.12.0 distribution with its SHA-256 verified before compiling.

## Day construction

In `lean/DayDoubling29.lean`, `intervalEndpoints` and `identifiedIntervals` check each specified interval, including the inverse images above the original cube. `inducedProductOrders` verifies the product comparison at each step. `stageCardinalities` checks the successive counts 1, 2, 4, 8, 10, 14, 19, 29. The final three declarations `sameCarrier`, `mapInjective`, and `mapOrder` give a bijection that preserves and reflects the displayed order. Day's general characterization is cited in the mathematical proof.

## Paper and diagram

Verify the diagram against the full cover list with `python3 -IB checks/make_hasse.py checks/lattice29.json figures/hasse.tex --check`. Removing the last flag regenerates the drawing. Rebuild the paper with pdfLaTeX and the standard LaTeX packages listed in its preamble. Run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice from the root to resolve references.

For the standalone vector figure, change to `figures/` and run `pdflatex -no-shell-escape -halt-on-error -jobname=hasse standalone.tex`. Both PDFs use the identical generated figure source.
