# Three edge multipliers suffice for strong NP-completeness of quantized unbounded flow

Peiwei Wu and Qian Peng

**[Read the paper](paper.pdf)** · [LaTeX source](paper.tex) · [Cite the preprint and supplement](https://doi.org/10.5281/zenodo.24746348)

A network edge of weight 6, for example, can carry any signed multiple of six. Even with just three weights, 6, 10 and 15, and all vertex lower bounds between −21 and 20, deciding feasibility is strongly NP-complete on simple bipartite graphs. The reduction encodes a perfect three-dimensional matching in the slack vector of a flow. The color classes impose congruences modulo 2, 3 and 5. A total-slack count turns all three sets of congruences into exact coverage.

## Verification

[QuantizedFlow.lean](QuantizedFlow.lean) proves the following statements for finite index sets. The source prints the axiom dependencies of all three principal declarations.

| Declaration in namespace `NiceDomination` | Mathematical statement |
|---|---|
| `matching_indicator_iff_slack` | For each specified vector, being the indicator of a perfect matching is equivalent to being nonnegative and realizable as the slack of the constructed flow. |
| `matching_iff_domination` | The explicit weighted incidence columns give the matching-existence equivalence, with all lower bounds in the claimed interval. |
| `subdivision_iff` | Subdividing every edge at a fresh zero-demand vertex preserves feasibility in both directions. |

The graph-size bounds, the simple bipartite structure after subdivision and membership in NP are proved in the paper. The two standard complexity inputs are Karp's three-dimensional matching problem and polynomial-time integer normal forms.

Install [elan](https://lean-lang.org/install/) and use the pinned Lake project:

```sh
lake exe cache get
lake build
```

For the independent finite check, install SymPy 1.14.0 and run:

```sh
python3 verification/check_small.py
```

The script compares the complete sets of feasible slacks and matching indicators for every one of the 256 subfamilies of the eight binary triples, using column Hermite normal forms to test lattice membership. Results are recorded in [the finite check](verification/exhaustive.txt) and [the Lean check](verification/kernel.txt). The PDF can be rebuilt with `tectonic paper.tex`.

## Question and earlier work

Dave Pritchard posed the [flow question](https://cstheory.stackexchange.com/questions/5119) and [lattice question](https://mathoverflow.net/questions/56281) in 2011. The paper explains how [Di Summa's cyclic inequality systems](https://arxiv.org/abs/2611.08304) imply hardness for binary-encoded network weights. The fixed three-weight result uses the matching reduction. [First archived version](https://doi.org/10.5281/zenodo.24737158).

## Author contributions and use of AI

Peiwei Wu and Qian Peng present this work jointly. Codex developed the matching reduction, checked its Lean formalization, traced the relation to the cyclic integer-programming result, and drafted and revised the manuscript.

## License

The manuscript is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean and Python sources are distributed under the [Apache License 2.0](LICENSE-CODE). Mathlib and its dependencies retain their upstream licenses.
