# Mathematical verification report

This adversarial review was performed with AI assistance. The release has not undergone formal human peer review.

## Statement and construction

For a finite lattice with bottom, regard a nonzero element as join-irreducible when it is not the join of two strictly smaller elements. The count for a candidate includes that element itself. These conventions agree with Segovia's formulation. [Original question](https://mathoverflow.net/questions/488778/counter-example-to-a-strengthening-of-frankls-conjecture-on-lattices)

Use the inclusive intervals from a to ab and from a to ac in the eight-element Boolean cube. In each of the four doubling steps, the active interval is the full inverse image of the specified original interval. The least and greatest lifts of its endpoints bound this inverse image. The checker also tests interval equality in the current order before every doubling. Three full doublings of a singleton produce the initial cube, so Day's characterization applies to the final lattice. The sizes of the fibres over a, ab, ac are 16, 4, 4. The five remaining base points have one lift each, giving 29 points. [Mühle, Theorem 2.4 and preceding doubling definition](https://arxiv.org/pdf/1708.02104#page=6)

The least lifts of a, b and c have filters of sizes 25, 7 and 7. Four further join-irreducibles arise from the four independent doubling bits. Each sees ten of the twenty points in its two active base fibres, all four points in the other doubled two-letter fibre, and the top, for a total of fifteen. Exhaustive lower-cover enumeration gives precisely these seven join-irreducibles. In the zero-based data file their labels and upper-filter sizes are

| Label | 1 | 2 | 3 | 5 | 9 | 17 | 22 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Upper-filter size | 25 | 15 | 15 | 15 | 15 | 7 | 7 |

The upper bounds common to labels 17 and 22 are 27 and 28, with 27 strictly below 28. Thus their join is 27. Its only strict upper bound is the top 28, so it is a coatom.

## Two independent congruence counts

1. One algorithm constructs all principal congruences of covering pairs by propagating equalities through both lattice operations. It generates their joins starting with the identity congruence. This exhausts the congruences because each congruence class is a convex sublattice, and related elements can be connected by chains of collapsed coverings through their meet.
2. The second algorithm reconstructs joins and meets from the Hasse edges. It branches on equalities and disequalities between unordered pairs of points, saturating forced equalities under all one-argument translations of meet and join. An equality branch is pruned only when a forced equality violates a previous disequality. Every congruence follows a unique compatible branch. A candidate relation is checked directly for translation compatibility. Compatibility with binary operations follows by changing the two inputs successively.

Both methods find 29 congruences, seven of which are join-irreducible. For each join-irreducible they collapse its unique lower cover. For each meet-irreducible they collapse its unique upper cover. Both maps are bijections onto the seven join-irreducible congruences. This is the finite congruence-uniformity criterion. The order has 58 covers. Both methods reproduced the same results when run in a fresh extraction.

## Formal evidence

The base Lean module checks all 29 points, agreement with the displayed coordinate order, the partial order laws, lattice bounds, the binary definition of join-irreducibility, all seven filter sizes, the full witness list and its join. The eight audited declarations in this module use only `propext`.

The Day-doubling module constructs the singleton, the three whole-interval doublings giving the cube, and the four specified interval doublings. The successive sizes are 1, 2, 4, 8, 10, 14, 19 and 29. Seven audited declarations check the interval endpoints, inverse images, induced orders and final order isomorphism. Six declarations use only `propext`, and the carrier-surjectivity proof also uses `Quot.sound`. Day's general characterization is an external theorem used in the written argument. The two independent enumerations above also establish congruence uniformity directly from the concrete order. See the release's axiom log for the complete inventory.

**Conclusion.** The construction meets the requested congruence-uniform restriction and refutes the proposed join-to-top strengthening. Frankl's general union-closed sets conjecture remains open. The originality review is recorded separately.

An additional direct Lean proof now classifies all congruences of the 29-element lattice. The formal predicate ranges over arbitrary proposition-valued equivalence relations compatible with both operations. Each irreducible edge generates the least congruence identifying its endpoints, and both canonical maps are bijective. The final theorem combines this with the witness list and its coatom join on the same carrier. The proof uses the standard axioms listed in the [axiom audit](verification/axioms.txt).
