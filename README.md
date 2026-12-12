# A Doubly Exponential Cut-off for Random Population Control

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25134899.svg)](https://doi.org/10.5281/zenodo.25134899)

[Preprint](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean development](lean) · [Exact checks](verification)

A controller sees a finite population of copies of a Markov decision process and broadcasts one action to all of them. Each copy moves independently. If the controller fails to bring them all into the target set at the same time with probability one for some population size, how large can the **first** such size be?

This is the cut-off question in [Gimbert, Mascle and Totzke, ICALP 2026, article 180, §8](https://doi.org/10.4230/LIPIcs.ICALP.2026.180). The paper proves the conjectured doubly exponential upper bound. For $s=\max(2,|S|)$, the least losing population size, when finite, satisfies

$$
 n_\ast \ \le\ 2^{2^{\rho(s)}}, \qquad \rho(s)=24(s+2)+(4+4(s+2)^3)(s+1).
$$

The paper also gives a fully specified variant of the original lower construction with $2u+6$ states and first loss exactly $2^{2^u}+u$ for every integer $u\ge1$. This matches the tower height, not the degree in the inner exponent. The target is simultaneous reachability; it need not be absorbing. No claim about general omega-regular objectives is made.

## What makes the finite test work

For the quantitative statement only, replace transition probabilities by uniform laws on the same supports. The explicit test size $K_0$ is defined in (1) of the preprint. A supremal success probability of at least $1-1/K_0$ at that one size suffices for almost-sure success at every size. The qualitative conclusion transfers to the original probabilities; the numerical success estimate need not.

The proof uses two different facts. A run selected for its small conditional risk provides a regular language of action instructions whose possible successors remain controlled. A quantitative theorem on fair sequential flows produces paths for any prescribed finite population. To recover from off-path outcomes, exchange two labels after their first meeting. Before a chosen token enters a site with at least $B$ tokens, the expected number of distinct labels it has met is at most $2sB$, regardless of the time horizon. This permits a fixed smaller experiment to avoid those contacts at low cost. Successively promoting exceptional groups closes the finite arena.

## Verification boundary

The main Lean declaration is **Cutoff.Levels.FiniteDP.cutoff** in [Dynamic.lean](lean/Dynamic.lean). The near-certainty version is **Cutoff.Levels.threshold** in [Conclusion.lean](lean/Conclusion.lean). In Lean, winning means membership in a finite closed arena with positive paths to the goal. Section 2 proves the equivalence with the original almost-sure objective, including the reduction to stationary strategies and the normalization of support laws.

The kernel-checked argument takes two explicitly stated mathematical inputs, not new Lean axioms:

1. [FiniteDP](lean/Dynamic.lean) supplies bounded values satisfying the one-step Bellman inequalities and near-optimal finite-horizon count policies with their usual trajectory laws. See [Plan](lean/FiniteLaw.lean) and [Super](lean/Subroll.lean). Section 2 explains the instantiation by finite backward induction, increasing horizons and continuation policies. No projection inequality or comparison of distinct population sizes is assumed.
2. [RegularBound](lean/LinearFlow.lean) specializes [Optimal Sequential Flows](https://doi.org/10.4230/LIPIcs.ICALP.2026.98) to unit/infinite capacities, one fresh sink, and a loose size bound. See [full version, Definition 12, Remark 36 and Theorem 37](https://arxiv.org/abs/2511.13806v2). This published theorem is invoked, not reproved.

| Proof step | Entry points |
| --- | --- |
| First-contact exchange, fixed bundle, stopped-prefix risk | [Exchange](lean/Exchange.lean), [Average](lean/Average.lean), [Visibility](lean/Visibility.lean), [ThinLabels](lean/ThinLabels.lean) |
| Quantitative scales and stable patterns | [Scale](lean/Scale.lean), [Plateau](lean/Plateau.lean), [Resources](lean/Resources.lean) |
| Simultaneous prescriptions and closure | [Lucky](lean/Lucky.lean), [Packing](lean/Packing.lean), [Letters](lean/Letters.lean) |
| Integral routing and the automaton | [Integral](lean/Integral.lean), [Transit](lean/Transit.lean), [LinearFlow](lean/LinearFlow.lean), [Automaton](lean/Automaton.lean) |
| Projection, deletion and arena assembly | [Observe](lean/Observe.lean), [Arena](lean/Arena.lean), [Pure](lean/Pure.lean), [Conclusion](lean/Conclusion.lean), [Dynamic](lean/Dynamic.lean) |

The lower construction in §9 is a paper proof. The [exact scripts](verification) are regression checks, not a substitute for the infinite-family arguments.

## Reproduce

Use Bash, Git, Python 3.10+, elan, Lean 4.33.1 and Mathlib revision **0df444a360eaa60ab8c11dca51a86af692955474**. From the repository root:

```sh
sha256sum -c SHA256SUMS
bash verification/python.sh
cd lean
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' *.lean | sort -u)
lake build
cd ..
bash verification/lean.sh
```

The [Lean transcript](verification/lean-output.txt) covers 34 freshly compiled modules and 91 axiom reports with warnings as errors. The allowed axioms are propext, Classical.choice and Quot.sound. The [Python transcript](verification/python-output.txt) includes:

- [Exchange](verification/exchange.py): 707,516 finite trajectory checks and three exact infinite-horizon calculations.
- [Prescriptions](verification/letters.py): 2,116 prescriptions and 6,468 off-path closure checks.
- [Capacities](verification/capacity_exact.py): 209,952 comparisons of labelled paths against histogram allocations, including an example requiring rerouting.
- [Counter](verification/counter.py): exact first losses 5 and 18 for one and two bits, using finite stochastic winning arenas.
- [Projection](verification/projection_stress.py): 316,800 Bellman comparisons with hidden coordinates, including objectives not closed under deletion.

**Disclosure.** Substantial AI assistance was used in developing the mathematical arguments, Lean proofs, scripts and exposition. This preprint has not been peer reviewed. Successful reproduction does not establish priority.
