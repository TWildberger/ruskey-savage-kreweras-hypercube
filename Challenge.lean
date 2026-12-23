/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Pi

/-!
# The Ruskey–Savage Problem: Kreweras's Conjecture and Fink's Strong Perfect-Matching Extension Theorem (`Challenge.lean`)

*References:*
- [F. Ruskey and C. Savage, Hamilton cycles that extend transposition matchings in Cayley graphs of $S_n$, *SIAM J. Discrete Math.* 6 (1993), 152–166](https://doi.org/10.1137/0406012)
- [G. Kreweras, Matchings and Hamiltonian cycles on hypercubes, *Bull. Inst. Combin. Appl.* 16 (1996), 87–91]
- [J. Fink, Perfect matchings extend to Hamilton cycles in hypercubes, *J. Combin. Theory Ser. B* 97 (2007), 1074–1076](https://doi.org/10.1016/j.jctb.2007.02.007)
- [J. Fink and T. Mütze, Matchings in hypercubes extend to long cycles, *SIAM J. Discrete Math.* 39 (2025), 1826–1854](https://arxiv.org/abs/2401.01769)

Inlines the exact upstream `SimpleGraph.hypercube` definition from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean` and states
`RuskeySavage.ruskey_savage.variants.perfect` and
`RuskeySavage.ruskey_savage.variants.perfect_complete` verbatim from
`FormalConjectures/Other/RuskeySavage.lean` (`google-deepmind/formal-conjectures`
commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`) over stock Mathlib `v4.36.0`.
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h :=
    Eq.trans (congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm)).symm h
  loopless.irrefl _ h :=
    Nat.zero_ne_one
      (Eq.trans
        (Eq.trans
          (congrArg Finset.card (Finset.filter_false_of_mem fun _ _ => not_ne_iff.mpr rfl))
          Finset.card_empty).symm
        h)

instance (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))

@[simp]
theorem hypercube_adj {n : ℕ} {u v : Fin n → Bool} :
    (hypercube n).Adj u v ↔ #{i | u i ≠ v i} = 1 := Iff.rfl

end SimpleGraph

open SimpleGraph

namespace RuskeySavage

/-- Every perfect matching of $Q_n$, $n \ge 2$, extends to a Hamiltonian cycle [Fi07]. This was
conjectured by Kreweras [Kr96]. -/
theorem ruskey_savage.variants.perfect (n : ℕ) (hn : 2 ≤ n) (M : (hypercube n).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ (a : Fin n → Bool) (p : (hypercube n).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet := by
  sorry

/-- The strong form of [Fi07]: every perfect matching of the complete graph on the vertices of
$Q_n$, $n \ge 2$, extends to a Hamiltonian cycle whose other edges are edges of $Q_n$
(see [FM25, Theorem 2]). -/
theorem ruskey_savage.variants.perfect_complete (n : ℕ) (hn : 2 ≤ n)
    (M : (⊤ : SimpleGraph (Fin n → Bool)).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ (a : Fin n → Bool) (p : (⊤ : SimpleGraph (Fin n → Bool)).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet ∧
        p.edgeSet \ M.edgeSet ⊆ (hypercube n).edgeSet := by
  sorry

end RuskeySavage
