# Public Exposition & Specification Audit — The Ruskey–Savage Problem: Kreweras's Conjecture and Fink's Strong Theorem

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`

---

## 1. Mathematical Overview

### 1.1 Background: Ruskey–Savage (1993), Kreweras (1996), and Fink's $K_{2^n}$ Strengthening (2007)

Ruskey and Savage (1993) asked whether every matching $M \subseteq E(Q_n)$ of the $n$-dimensional hypercube $Q_n$ ($n \ge 2$) extends to a Hamiltonian cycle of $Q_n$. While the general conjecture remains open for arbitrary non-perfect matchings in dimension $n \ge 6$ using $\ge 6$ coordinate directions, Germain Kreweras (1996) independently conjectured the critical extremal case where $M$ is a **perfect matching** of $Q_n$ ($|M| = 2^{n-1}$).

Attempting direct induction on subcubes for hypercube matchings stalls immediately because restricting and modifying a matching inside a subcube $Q_{n-1}$ requires adding auxiliary pairing edges that need not be hypercube edges of $Q_{n-1}$. Jiří Fink (2007) overcame this obstruction by strengthening the induction hypothesis from $Q_n$ to the **complete graph** $K_{2^n}$ on $V(Q_n) = (\mathrm{Fin}\ n \to \mathrm{Bool})$:

> **Theorem (`ruskey_savage.variants.perfect_complete`, Fink 2007).** *For every $n \ge 2$ and every perfect matching $M$ of $K(Q_n)$, there exists a Hamiltonian cycle $C$ of $K(Q_n)$ such that $E(M) \subseteq E(C)$ and $E(C) \setminus E(M) \subseteq E(Q_n)$.*

When $E(M) \subseteq E(Q_n)$, both $E(M)$ and $E(C) \setminus E(M)$ lie in $E(Q_n)$, so $C$ transfers immediately to a Hamiltonian cycle of $Q_n$ (`ruskey_savage.variants.perfect`).

### 1.2 Coordinate-Selected Single-Case Induction (`RuskeySavageProofs.lean`)

Every perfect matching $M$ of $K(Q_n)$ determines a fixed-point-free involution $\mu : V \to V$ ($\mu(v) \ne v$, $\mu(\mu(v)) = v$, and $\{u, v\} \in M \iff \mu(u) = v$). Because $M$ has $2^{n-1}$ vertex-disjoint edges, any Hamiltonian cycle extending $M$ alternates strictly between $M$-edges and $Q_n$-edges (`AltCycle`):
$$x_0 \stackrel{M}{\text{---}} \mu(x_0) \stackrel{Q_n}{\text{---}} x_1 \stackrel{M}{\text{---}} \mu(x_1) \stackrel{Q_n}{\text{---}} \cdots \stackrel{M}{\text{---}} \mu(x_{m-1}) \stackrel{Q_n}{\text{---}} x_0, \qquad m = 2^{n-1}.$$

1. **Base case $n = 2$ (`fink_base_two`):** $K_4$ has exactly three perfect matchings determined by $\mu(00) \in \{01, 10, 11\}$. Even for the antipodal diagonal matching $\{\{00, 11\}, \{01, 10\}\}$, the alternating cycle $(00, 11, 01, 10)$ uses the two $Q_2$-edges $\{11, 01\}$ and $\{10, 00\}$.
2. **Eliminating the $0$-cross-edge branch (`fink_step`):** For $n + 1 \ge 3$, let $z_0 = 0^{n+1}$. Since $\mu(z_0) \ne z_0$, there exists a coordinate $i_0 \in \mathrm{Fin}(n + 1)$ with $\mu(z_0)(i_0) = \mathrm{true} \ne \mathrm{false} = z_0(i_0)$. Splitting along $i_0$ via `Fin.insertNth i₀` into $V_0 = \{v : v(i_0) = \mathrm{false}\}$ and $V_1 = \{v : v(i_0) = \mathrm{true}\}$ guarantees that $\{z_0, \mu(z_0)\}$ crosses the cut! Since the non-crossing vertices $T_0 \subseteq V_0$ carry a fixed-point-free involution (`even_card_of_fpf_involution`) and $|V_0| = 2^n$ is even ($n \ge 2$), the cross-endpoint set $S_0 = \{x \in \{0,1\}^n : \mu(e_0(x))(i_0) = \mathrm{true}\}$ has **positive even cardinality** $2k \ge 2$.
3. **Alternating decomposition and in-place segment substitution (`splitAtCross` & `AltCycle.ofSegs`):**
   - Pairing $S_0$ arbitrarily via `pairSwap` yields a fixed-point-free involution $\mu_0$ on $\{0, 1\}^n$, which by the induction hypothesis admits an alternating cycle $C_0$.
   - Rotating $C_0$ to start at an $S_0$-pair (`AltCycle.rotateTo`) and splitting at all $k$ auxiliary $S_0$-pairs (`splitAtCross`) partitions $V_0$ into $k$ alternating internal segments (`AltSeg`), which extend across their $2k$ genuine $M_{\mathrm{cross}}$-edges to $k$ alternating segments $\Pi_1, \dots, \Pi_k$ with endpoints $(e_1(u_j), e_1(w_j))$ in $V_1$.
   - Pairing $(u_j, w_j)$ via `pairSwap` on $V_1$ defines a fixed-point-free involution $\mu_1$ on $\{0, 1\}^n$, yielding an alternating cycle $C_1$. Replacing each auxiliary pair $(u_j, w_j)$ (or $(w_j, u_j)$) in $C_1$ in-place by $\Pi_j$ (or its reversal $\Pi_j^{\mathrm{rev}}$) preserves every boundary $Q_{n+1}$-transition and visits every vertex of $V_0 \sqcup V_1$ once (`matchedChunks.Perm chunks`), producing a single Hamiltonian cycle with zero subcycles for every $k \ge 1$.

---

## 2. Specification & Multi-Kernel Parity Audit

1. **Verbatim Upstream Definition & Signature Alignment (`Challenge.lean` & `Solution.lean`):**
   - `SimpleGraph.hypercube`, its `DecidableRel` instance, and `SimpleGraph.hypercube_adj`: aligned with `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean`, using pure term-mode `symm` and `loopless` proof terms so `Challenge` and `Solution` emit identical constant ASTs (`mismatches=0`).
   - `SimpleGraph.Subgraph.IsPerfectMatching` and `SimpleGraph.Walk.IsHamiltonianCycle`: imported directly from stock Mathlib `v4.36.0` (`Mathlib.Combinatorics.SimpleGraph.{Matching,Hamiltonian}`).
   - `RuskeySavage.ruskey_savage.variants.perfect` and `RuskeySavage.ruskey_savage.variants.perfect_complete`: match `FormalConjectures/Other/RuskeySavage.lean` at `e67fd72ee1f47cc0f1056536be90f642ba124d55` character-for-character.
2. **Axiom & Kernel Replay Hygiene (`Audit.lean` & `leanchecker`):**
   - `Audit.lean` verifies at compile time that both public theorems depend only on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`) and enforces byte-for-byte declaration-skeleton parity between `Challenge.lean` and `Solution.lean`, independently replayed with `leanchecker --fresh Solution`.
