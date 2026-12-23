/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Pi
import RuskeySavageProofs

/-!
# The Ruskey–Savage Problem: Complete `0`-Placeholder Solution Module (`Solution.lean`)

Matches `Challenge.lean` declaration-for-declaration and discharges
`RuskeySavage.ruskey_savage.variants.perfect` and
`RuskeySavage.ruskey_savage.variants.perfect_complete` via `RuskeySavageProofs`.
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
  exact RuskeySavageProofs.perfect_proof SimpleGraph.hypercube (fun {_ _ _} => Iff.rfl) n hn M hM

/-- The strong form of [Fi07]: every perfect matching of the complete graph on the vertices of
$Q_n$, $n \ge 2$, extends to a Hamiltonian cycle whose other edges are edges of $Q_n$
(see [FM25, Theorem 2]). -/
theorem ruskey_savage.variants.perfect_complete (n : ℕ) (hn : 2 ≤ n)
    (M : (⊤ : SimpleGraph (Fin n → Bool)).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ (a : Fin n → Bool) (p : (⊤ : SimpleGraph (Fin n → Bool)).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet ∧
        p.edgeSet \ M.edgeSet ⊆ (hypercube n).edgeSet := by
  exact RuskeySavageProofs.perfect_complete_proof SimpleGraph.hypercube (fun {_ _ _} => Iff.rfl) n hn M hM

end RuskeySavage
