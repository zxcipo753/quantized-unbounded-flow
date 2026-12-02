# Three edge multipliers suffice for strong NP-completeness of quantized unbounded flow

Peiwei Wu and Qian Peng · The University of Melbourne · December 2, 2026.

An edge of an undirected network may carry any integer multiple of its prescribed weight, in either direction. Given a lower bound on the net inflow at each vertex, can all bounds be met? We show that this decision problem is strongly NP-complete even when the only edge weights are 6, 10 and 15 and every lower bound lies between -21 and 20. The reduction from three-dimensional matching uses the three weights to force one unit of slack in each matching constraint. Subdividing the edges preserves feasibility, so the hardness holds also for simple bipartite graphs.
 
## Manuscript and independent checks

- [Read the paper](paper.pdf) or compile [the LaTeX source](paper.tex) with Tectonic.
- [QuantizedFlow.lean](QuantizedFlow.lean) proves the matching equivalence, the explicit column-lattice interpretation the bound on all demands, and feasibility in both directions after subdividing every edge. The resulting simple bipartite graph, the bit-complexity analysis, and the citations to three-dimensional matching and integer normal forms are explained in the paper.
- With the Lean toolchain managed by elan, run `lake exe cache get` and then `lake build` in this directory. The manifest pins Mathlib and its dependencies. A direct check `lake env lean QuantizedFlow.lean` prints the axioms of both checked results.
- The optional [finite check](verification/check_small.py) uses SymPy. Run `python3 verification/check_small.py` with SymPy 1.14.0. It compares exhaustive matching selection against Hermite normal form membership on all 256 subfamilies of the eight triples with two elements of each color. See [the output](verification/exhaustive.txt) and [the Lean check](verification/kernel.txt).
- The [platform proof and statement](https://github.com/lefttosolve2/open-math-agents/pull/178342) are also available at the recorded commit.

## Provenance

Dave Pritchard posed the [lattice question](https://mathoverflow.net/questions/56281) and its [flow equivalent](https://cstheory.stackexchange.com/questions/5119) in 2011. Di Summa's [cyclic integer-programming construction](https://arxiv.org/abs/2611.08304) yields hardness with binary-encoded weights after row scaling. The present restriction to three constant multipliers and bounded demands follows from a different reduction.

## Author contributions and use of AI

Peiwei Wu and Qian Peng present this work jointly. Codex developed the matching reduction, checked its Lean formalization, traced the relation to the cyclic integer-programming result and drafted the manuscript.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code is available under the [Apache License 2.0](LICENSE-CODE).
