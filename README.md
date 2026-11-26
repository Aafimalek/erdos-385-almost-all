# Erdős Problem 385 for almost all n

Let $p(m)$ be the least prime factor of $m$ and

$$F(n) = \max_{m < n,\ m \text{ composite}} \bigl(m + p(m)\bigr).$$

Erdős, Eggleton and Selfridge asked whether $F(n) > n$ for all sufficiently large $n$, whether $F(n) - n \to \infty$, and whether perhaps always $F(n) \ge n + (1 - o(1))\sqrt n$. These are [Erdős Problem #385](https://www.erdosproblems.com/385); [Problem #430](https://www.erdosproblems.com/430) is equivalent to the first question. All three are open. Terence Tao [explained](https://terrytao.wordpress.com/2024/08/19/erdos-problem-385-the-parity-problem-and-siegel-zeroes/) why the question for every large $n$ appears to need progress on the parity problem.

This repository proves, in Lean 4 with Mathlib, that the questions have a positive answer for almost all $n$.

## Results

| Lean theorem | Statement | Assumptions |
| --- | --- | --- |
| `Erdos385.erdos_385.variants.almost_all` | For every fixed $T$, the $n$ with $F(n) \le n + T$ have natural density zero. | none |
| `Erdos385.almost_all_of_tendsto_div_log` | If $T(X)/\log X \to 0$, then $F(n) \le n + T(X)$ for only $o(X)$ integers $n < X$. | none |
| `Erdos385.erdos_385.variants.lb_almost_all_of_classical` | For every $\varepsilon > 0$, the $n$ with $F(n) < n + (1 - \varepsilon)\sqrt n$ have natural density zero. | three classical results, below |

Since $F(n) < n + \sqrt n$ always, the third theorem gives $F(n) = n + (1 - o(1))\sqrt n$ for almost all $n$, conditionally on the three results below.

The statements use the definitions of `F`, `Nat.Composite`, `Set.partialDensity` and `Set.HasDensity` from the [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) repository, copied verbatim. The first and third theorems are proposed there as variants of Problem 385.

### The three hypotheses of the √n theorem

Mathlib does not yet contain these results, so the theorem takes them as hypotheses. Each is a classical theorem of analytic number theory, or a weak consequence of one.

1. `hMV`: the mean value theorem for Dirichlet polynomials of Montgomery and Vaughan (J. London Math. Soc. (2) 8 (1974)), in the weak form $\int_{-T}^{T}\bigl|\sum_{n\le N} b_n n^{-it}\bigr|^2\,dt \le (2T + CN)\sum_{n \le N}|b_n|^2$.
2. `hθ`: the prime number theorem with error $|\vartheta(x) - x| \le Cx/(\log x)^{10}$ for $x \ge 2$, a consequence of the de la Vallée Poussin error term.
3. `hPS`: for $Y \ge Y_0$, $\sqrt Y/4 \le P_1$, $P_2 \le 4\sqrt Y$ and $1 \le |t| \le Y^2$, the bound $\bigl|\sum_{P_1 \le p \le P_2} p^{-1-it}\bigr| \le C\bigl(1/(|t|\log Y) + (\log Y)^{-5}\bigr)$. It follows from the Vinogradov–Korobov zero-free region through the truncated explicit formula; Lemma 8 of the [research note](https://github.com/Aafimalek/novel-discoveries/blob/main/erdos-385-430/paper/erdos-385-430.pdf) derives it with $\exp(-c(\log Y)^{1/3}(\log\log Y)^{-1/3})$ in place of $(\log Y)^{-5}$.

Everything else is proved: Plancherel for smoothed prime counts, the factorization into Dirichlet polynomials, the dyadic mean-square bound, the long-average lower bound, the count of exceptions in a block and the covering argument. The Lean proofs give density zero; the rate $O(X/(\log X)^A)$ for the exceptions in the √n theorem is in the written note only.

## Checking

Every proof depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake exe cache get
lake build                                         # prints the axioms of the main theorems
lake comparator --config=comparator-almost-all.json
lake comparator --config=comparator-sqrt-almost-all.json
```

`lake comparator` (Lean 4.35 or later, needs `bwrap`) checks that each theorem in `Palomar/*/Solution.lean` proves the statement in the matching `Palomar/*/Challenge.lean`, which imports only Mathlib.

| Path | Contents |
| --- | --- |
| `Palomar/AlmostAll/` | Challenge and Solution for the two unconditional theorems |
| `Palomar/SqrtAlmostAll/` | Challenge and Solution for the conditional √n theorem |
| `Erdos430.lean` | Definitions and reductions (Problem 430 is equivalent to part (i) of Problem 385) |
| `Erdos430Density.lean` | Variance bound for reduced residues in an interval, and the density theorems |
| `Erdos430Sqrt/` | The √n theorem from the three hypotheses (`Final.lean` has the main theorem) |
| `formalization.yaml` | Metadata: sources, provenance, automation, review |

## Prior work and novelty

The problem page lists Problem 385 as open. Tao's 2024 post and its comments record that the $n$ with $F(n) \le n$ have density zero, since each is one more than a prime, and suggest that an almost-all version of the stronger questions should be within reach. We found no earlier proof of the statements above on the problem page, in the comments on Tao's post, or in a search of arXiv. Gafni and Tao ([arXiv:2508.06463](https://arxiv.org/abs/2508.06463)) proved a related almost-all result about rough numbers in prime gaps; it concerns a different question of Erdős and does not imply these statements. Novelty is not established beyond these searches. The informal proofs are in the [research note](https://github.com/Aafimalek/novel-discoveries/blob/main/erdos-385-430/paper/erdos-385-430.pdf), which has not been refereed.

## How this was made

The work is AI-assisted. The proofs in the note and the Lean development were produced with Claude Code (Anthropic), directed by the author; OpenAI Codex was used in earlier sessions of the same project. The Lean kernel checks every proof, and Comparator checks each Challenge statement against its Solution. Details are in `formalization.yaml`.

## Licence

MIT. See [LICENSE](LICENSE).
