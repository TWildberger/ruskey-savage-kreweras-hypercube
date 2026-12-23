# The Ruskey–Savage Problem: Kreweras's Conjecture & Fink's Strong Perfect-Matching Extension Theorem (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of Jiří Fink's (2007) strong perfect-matching Hamiltonian extension theorem and Germain Kreweras's (1996) hypercube conjecture from the Ruskey–Savage (1993) problem family, aligned character-for-character with [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e67fd72ee1f47cc0f1056536be90f642ba124d55) commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`.

## Verified Public Theorems (`comparator.json`)

1. **`RuskeySavage.ruskey_savage.variants.perfect`** (*Kreweras 1996; Fink 2007*):
   For every $n \ge 2$ and every perfect matching $M$ of the $n$-dimensional hypercube $Q_n$ (`SimpleGraph.hypercube n` on `Fin n → Bool`), there exists a Hamiltonian cycle `p` of $Q_n$ satisfying `M.edgeSet ⊆ p.edgeSet`.
2. **`RuskeySavage.ruskey_savage.variants.perfect_complete`** (*Fink 2007, J. Combin. Theory Ser. B 97, pp. 1074–1076*):
   For every $n \ge 2$ and every perfect matching $M$ of the complete graph `(⊤ : SimpleGraph (Fin n → Bool))`, there exists a Hamiltonian cycle `p` of `⊤` such that `M.edgeSet ⊆ p.edgeSet` and every remaining edge lies in $Q_n$ (`p.edgeSet \ M.edgeSet ⊆ (hypercube n).edgeSet`).

## Supporting Architecture (`RuskeySavageProofs.lean`)

- **`RuskeySavageProofs.even_card_of_fpf_involution` & `pairSwap`**: Establishes parity of fixed-point-free involution domains and constructs explicit even-list involutions on subcube cross-cuts.
- **`RuskeySavageProofs.AltCycle`, `AltSeg`, `AltCycle.rotateTo`, & `AltCycle.ofSegs`**: Represents alternating `(M, Q_n)` Hamiltonian cycles and reversible alternating path segments with block-substitution composition.
- **`RuskeySavageProofs.fink_base_two`**: Direct 3-case exhaustion of all perfect matchings of $K_4$ over $Q_2$ (`0` `native_decide`).
- **`RuskeySavageProofs.splitAtCross` & `fink_step`**: Splits `(Fin (n + 1) → Bool)` along a coordinate `i₀` where `0` and `μ 0` differ (guaranteeing $2k \ge 2$ cross-edges of $M$ and eliminating the $k = 0$ degenerate case), decomposes the $V_{\text{false}}$ alternating cycle into $k$ segments covering $V_{\text{false}}$, induces the pushed endpoint pairing on $V_{\text{true}}$, and substitutes the $k$ segments into the $V_{\text{true}}$ alternating cycle.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=6 lake build Challenge Solution Audit
LEAN_NUM_THREADS=6 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.
