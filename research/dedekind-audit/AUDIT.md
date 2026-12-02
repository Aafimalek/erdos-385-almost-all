# Exact theorem replay

Lean 4.36.0, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
The Mathlib pin is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The pinned `DedekindZetaZeroFree.Main` Lake build completed successfully (29,250 jobs).
The two rational bridge modules and the terminal module were then checked with
`lean -DwarningAsError=true -o …` and zero exit status.
The terminal module uses the Lean module system so that the dependency
closure can be loaded without using legacy all-private imports.

The guarded outputs, both matched by Lean, were:

```text
'DedekindZetaZeroFree.dedekindZeta_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos385.erdos_385.variants.lb_almost_all_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exact terminal statement has one mathematical parameter condition, `0 < ε`.
It asserts natural density zero of `{n : ℕ | (Erdos385.F n : ℝ) < n + (1 - ε) * √n}`.
It does not assert that the exceptional set is finite or verify a quantitative exception bound.
