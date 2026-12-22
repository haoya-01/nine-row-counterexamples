# Counterexamples to Slobodin’s conjecture on nine-row cylinders

Li ChengHang

For every integer $j\ge 2$, the cylinder $P_{10j+8}\square C_9$ has a dominating
2-limited broadcast of cost $16j+14$. Conjecture 3.22.1 in
[Aaron Slobodin’s 2021 MSc thesis](https://dspace.library.uvic.ca/server/api/core/bitstreams/30438c0d-3d86-4fd3-9065-a8bc0d841a37/content#page=121) predicts a minimum of $16j+15$
there. The first counterexample has 28 columns and cost 46, one below
the prediction of 47.

## Statement and scope

The columns form an open path. Each column is a cycle of order nine.
Closing the length coordinate instead gives a different graph.
Each labelled vertex is assigned a strength in $\{0,1,2\}$. Only positive
strengths transmit. A vertex is covered when its graph distance from some
transmitter is at most that transmitter’s strength. Overlap is allowed.

In [Challenge.lean](Challenge.lean) a list gives the ordered columns, each
a function from the nine rows to the three strengths. Its length is the number
of path vertices. The path distance is the sum of the two truncated differences.
The shorter of the two cyclic distances gives the vertical distance.
Their sum is the graph distance because each edge changes one coordinate.
The cost is the sum of the strengths. `feasible m c` means that the cost is
exactly $c$. The predicate `minimum m c` also requires that no feasible cost be smaller.

The conjecture concerns every $m\ge 23$. For $m=10j+r$ with $0\le r<10$,
the proposed cost is $16j$ plus entry $r$ of the list
$(2,3,5,6,8,10,11,13,15,16)$, indexed from zero. The fallback clause of
`residueCharge` applies only at remainder 9 in this formula.

| Compared declaration | Mathematical claim |
| --- | --- |
| `NineRows.infinite_counterexamples` | For each $j\ge 2$, the length $10j+8$ is in range, the prediction is $16j+15$, and a feasible cost of $16j+14$ rules out the predicted minimum. |
| `NineRows.at28` | At length 28, cost 46 is feasible, the prediction is 47, and 47 is not minimum. |
| `NineRows.refutation` | The universal equality asserted in Conjecture 3.22.1 is false. |

The proposed upper bound survives. These statements give no lower bound on
the optimum and do not determine whether these are the only exceptions.
The exact minima, uniqueness and asymptotic enumeration in the larger paper
are outside this comparison. None of the three targets makes a claim about
lengths below 23.

## Construction

Use row labels modulo nine. Write $S_x$ and $D_x$ for a transmitter
of strength 1 and 2, respectively, on row $x$. Write $H_x$ for two transmitters
of strength 2 on rows $x-3$ and $x+3$, and $Z$ for an empty column.
Start with four columns $(S_x,H_x,Z,D_x)$. At every join move the row label
by $+4$ or $-4$. Insert $2j$ blocks $(D_x,Z,H_x,Z,D_x)$ using the new label
at each step, and finish with four columns $(D_x,Z,H_x,S_x)$ after a final move.

The three triples around $x$ and $x\pm3$ cover every empty column.
A column $H_x$ misses only row $x$, supplied from its own piece.
In a column $D_x$, the same piece supplies all rows except $x\pm4$.
These rows are adjacent on a nine-cycle, so the double across the join
supplies both. The ends cost 7 each and the blocks cost 8 each.
This gives $8+5(2j)$ columns at cost $14+8(2j)$.

[Solution.lean](Solution.lean) checks the local windows by kernel reduction,
then proves validity and cost by induction. The proof selects a particular
sequence of row moves. No external mathematical lemma or numerical certificate
is assumed. The three permitted axioms are `propext`, `Quot.sound` and
`Classical.choice`.

## Reproduction

The project uses Lean 4.36.0 and its standard library. From this directory run

~~~sh
lake build Solution Challenge
lake comparator --config comparator.json
~~~

The second command requires a supported Linux sandbox. The three deliberate
placeholders in the Challenge state the targets for comparison. The Solution
contains all proofs and does not import the Challenge.

## Sources and production

The mathematical source is Li ChengHang,
[Rigidity and exponential growth of minimum 2-limited broadcasts on nine-row strips](https://github.com/haoya-01/nine-row-broadcasts/blob/5a8ad7ecd8d32178518a7a0775a5ffdee758bbc2/paper/main.pdf),
v1, Sections 1.1 and 4 (Proposition 1 and Figure 2). The conjecture and
residue table come from [Slobodin, Section 3.22](https://dspace.library.uvic.ca/server/api/core/bitstreams/30438c0d-3d86-4fd3-9065-a8bc0d841a37/content#page=121).
For published bounds see [Slobodin, MacGillivray and Myrvold (2023)](https://doi.org/10.1016/j.dam.2023.05.031).

This is a self-contained adaptation of the author’s [v1 Lean sources](https://github.com/haoya-01/nine-row-broadcasts/tree/5a8ad7ecd8d32178518a7a0775a5ffdee758bbc2/lean/NineRows),
specifically Model, Windows, Family and Slobodin. The standalone proof combines
the relevant parts into one module, exposes the definitions and omits the
injection count and all other developments. The result and original
formalization were already public in v1.

Li ChengHang directed the research and is the author and maintainer.
OpenAI Codex assisted with mathematical constructions, proof exploration,
computational checks, Lean formalization and writing. Codex prepared this
standalone adaptation, its statement file, metadata and checks. The paper’s
original contribution and AI disclosure is on page 25 of the linked manuscript.
No independent human peer review of this adaptation is claimed.

This repository is released under the [MIT License](LICENSE).
The linked manuscript and third-party works retain their respective terms.
