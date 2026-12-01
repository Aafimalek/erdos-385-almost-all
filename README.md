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

## Prior work and the formalization

Tao's 2024 post and its discussion record the fixed-threshold case $T=0$. Gafni and Tao's [Lemma 2.1](https://arxiv.org/html/2508.06463v1#S2.Lem1), an auxiliary estimate in their work on rough numbers in prime gaps, also gives a route to both unconditional density statements above. Take $H=\lfloor(\log X)^{1/2}\rfloor$ and $z=\exp((\log X)^{1/4})$. The lemma leaves $O(X/(\log X)^{1/4})$ empty backward windows of length $H$ in a dyadic interval, up to endpoint adjustments. Another $O(XH/\log X)$ windows contain a prime. Each remaining window contains a composite $m<n$ with $p(m)\ge z$ and $n-m\le H$, giving $F(n)-n\ge z-H$. Summing over dyadic intervals proves the fixed-threshold result. For $T(X)=o(\log X)$ one can discard $n<\sqrt X$ and use the same estimate uniformly in the remaining intervals.

The Lean proofs here take a separate route via a reduced-residue variance bound and prove the exact statements above. The auxiliary estimate of Gafni and Tao does not give the sharp square-root bound. The [research note](https://github.com/Aafimalek/novel-discoveries/blob/main/erdos-385-430/paper/erdos-385-430.pdf) has not been refereed. The [ongoing square-root formalization](research/strong-pnt) reduces that theorem to a single higher-frequency estimate, which remains an assumption on this branch.

## How this was made

The work is AI-assisted. The proofs in the note and the Lean development were produced with Claude Code (Anthropic), directed by the author; OpenAI Codex was used in earlier sessions of the same project. The Lean kernel checks every proof, and Comparator checks each Challenge statement against its Solution. Details are in `formalization.yaml`.

## Licence

MIT. See [LICENSE](LICENSE).
