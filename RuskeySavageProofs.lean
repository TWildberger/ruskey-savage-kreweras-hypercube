/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

/-!
# Fink's Strong Perfect-Matching Extension Theorem & Kreweras's Conjecture (`RuskeySavageProofs.lean`)

Proves Jiří Fink's (2007) theorem (`RuskeySavage.ruskey_savage.variants.perfect_complete`) and
Kreweras's (1996) hypercube conjecture (`RuskeySavage.ruskey_savage.variants.perfect`) over stock
Mathlib `v4.36.0` with `0` `sorry`, `0` custom axioms, and `0` `native_decide`.
-/

@[expose] public section

namespace RuskeySavageProofs

open SimpleGraph
open scoped Finset

/-! ## Section 1: Fixed-Point-Free Involutions, Evenness, and `pairSwap` -/

lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (T : Finset α) (g : α → α),
      T.card = n →
      (∀ x ∈ T, g x ∈ T ∧ g (g x) = x ∧ g x ≠ x) →
      Even T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T g hcard hg
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨hgx_mem, hgx_inv, hgx_ne⟩ := hg x hx
      let T' := (T.erase (g x)).erase x
      have hx_in : x ∈ T.erase (g x) := Finset.mem_erase.mpr ⟨hgx_ne.symm, hx⟩
      have hcard1 : (T.erase (g x)).card + 1 = T.card := Finset.card_erase_add_one hgx_mem
      have hcard2 : T'.card + 1 = (T.erase (g x)).card := Finset.card_erase_add_one hx_in
      have hT'_lt : T'.card < n := by omega
      have hg' : ∀ z ∈ T', g z ∈ T' ∧ g (g z) = z ∧ g z ≠ z := by
        intro z hz
        have hz1 : z ≠ x ∧ z ∈ T.erase (g x) := Finset.mem_erase.mp hz
        have hz2 : z ≠ g x ∧ z ∈ T := Finset.mem_erase.mp hz1.2
        obtain ⟨hgz_mem, hgz_inv, hgz_ne⟩ := hg z hz2.2
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hgz_mem⟩⟩, hgz_inv, hgz_ne⟩
        · intro h; apply hz2.1; rw [← hgz_inv, h]
        · intro h; apply hz1.1; rw [← hgz_inv, h, hgx_inv]
      have hev' : Even T'.card := ih T'.card hT'_lt T' g rfl hg'
      have heq : T.card = T'.card + 2 := by omega
      rw [heq]
      exact hev'.add even_two

lemma even_card_bool_vec (n : ℕ) (hn : 2 ≤ n) : Even (Fintype.card (Fin n → Bool)) := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hcard]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨2 ^ k, ?_⟩
  rw [Nat.pow_succ]
  omega

def pairSwap {α : Type*} [DecidableEq α] : List α → α → α
  | a :: b :: rest, x => if x = a then b else if x = b then a else pairSwap rest x
  | _, x => x

lemma pairSwap_of_not_mem {α : Type*} [DecidableEq α] :
    ∀ (l : List α) {x : α}, x ∉ l → pairSwap l x = x
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, x, hx => by
    have hxa : x ≠ a := fun h => hx (by simp [h])
    have hxb : x ≠ b := fun h => hx (by simp [h])
    have hxr : x ∉ rest := fun h => hx (by simp [h])
    simp [pairSwap, hxa, hxb, pairSwap_of_not_mem rest hxr]

lemma pairSwap_mem {α : Type*} [DecidableEq α] :
    ∀ (l : List α), Even l.length → ∀ {x : α}, x ∈ l → pairSwap l x ∈ l
  | [], _, _, hx => by cases hx
  | [_], hev, _, _ => by
    rcases hev with ⟨k, hk⟩
    simp at hk
    omega
  | a :: b :: rest, hev, x, hx => by
    have hev' : Even rest.length := by
      rcases hev with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      simp at hk
      omega
    by_cases hxa : x = a
    · simp [pairSwap, hxa]
    · by_cases hxb : x = b
      · simp [pairSwap, hxb]
      · have hxr : x ∈ rest := by
          rcases List.mem_cons.mp hx with rfl | hx1
          · contradiction
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · contradiction
            · exact hx2
        have hrec := pairSwap_mem rest hev' hxr
        simp [pairSwap, hxa, hxb, hrec]

lemma pairSwap_ne {α : Type*} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → Even l.length → ∀ {x : α}, x ∈ l → pairSwap l x ≠ x
  | [], _, _, _, hx => by cases hx
  | [_], _, hev, _, _ => by
    rcases hev with ⟨k, hk⟩
    simp at hk
    omega
  | a :: b :: rest, hnd, hev, x, hx => by
    rcases List.nodup_cons.mp hnd with ⟨ha_nin, hnd1⟩
    rcases List.nodup_cons.mp hnd1 with ⟨_, hnd_rest⟩
    have hab : a ≠ b := fun h => ha_nin (by simp [h])
    have hev' : Even rest.length := by
      rcases hev with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      simp at hk
      omega
    by_cases hxa : x = a
    · subst hxa; simp [pairSwap, hab.symm]
    · by_cases hxb : x = b
      · subst hxb
        dsimp [pairSwap]
        simp [hab.symm, hab]
      · have hxr : x ∈ rest := by
          rcases List.mem_cons.mp hx with rfl | hx1
          · contradiction
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · contradiction
            · exact hx2
        simpa [pairSwap, hxa, hxb] using pairSwap_ne rest hnd_rest hev' hxr

lemma pairSwap_invol {α : Type*} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → Even l.length → ∀ {x : α}, x ∈ l → pairSwap l (pairSwap l x) = x
  | [], _, _, _, hx => by cases hx
  | [_], _, hev, _, _ => by
    rcases hev with ⟨k, hk⟩
    simp at hk
    omega
  | a :: b :: rest, hnd, hev, x, hx => by
    rcases List.nodup_cons.mp hnd with ⟨ha_nin, hnd1⟩
    rcases List.nodup_cons.mp hnd1 with ⟨hb_nin, hnd_rest⟩
    have hab : a ≠ b := fun h => ha_nin (by simp [h])
    have ha_rest : a ∉ rest := fun h => ha_nin (by simp [h])
    have hb_rest : b ∉ rest := hb_nin
    have hev' : Even rest.length := by
      rcases hev with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      simp at hk
      omega
    by_cases hxa : x = a
    · subst hxa; simp [pairSwap, hab.symm]
    · by_cases hxb : x = b
      · subst hxb
        dsimp [pairSwap]
        simp [hab.symm]
      · have hxr : x ∈ rest := by
          rcases List.mem_cons.mp hx with rfl | hx1
          · contradiction
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · contradiction
            · exact hx2
        have hy_mem : pairSwap rest x ∈ rest := pairSwap_mem rest hev' hxr
        have hya : pairSwap rest x ≠ a := fun h => ha_rest (h ▸ hy_mem)
        have hyb : pairSwap rest x ≠ b := fun h => hb_rest (h ▸ hy_mem)
        simp [pairSwap, hxa, hxb, hya, hyb, pairSwap_invol rest hnd_rest hev' hxr]

lemma even_length_flatMap_pair {α β : Type*} (u w : β → α) :
    ∀ (cs : List β), Even (cs.flatMap fun c => [u c, w c]).length
  | [] => by simp
  | _ :: rest => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    rcases even_length_flatMap_pair u w rest with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩

lemma pairSwap_flatMap_left {α β : Type*} [DecidableEq α] (u w : β → α) :
    ∀ (cs : List β), (cs.flatMap fun c => [u c, w c]).Nodup →
      ∀ {c : β}, c ∈ cs → pairSwap (cs.flatMap fun d => [u d, w d]) (u c) = w c
  | [], _, _, hc => by cases hc
  | c₀ :: rest, hnd, c, hc => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hnd ⊢
    rcases List.nodup_cons.mp hnd with ⟨hu₀_nin, hnd1⟩
    rcases List.nodup_cons.mp hnd1 with ⟨hw₀_nin, hnd_rest⟩
    rcases List.mem_cons.mp hc with rfl | hcrest
    · simp [pairSwap]
    · have huc_mem : u c ∈ rest.flatMap (fun d => [u d, w d]) :=
        List.mem_flatMap.mpr ⟨c, hcrest, by simp⟩
      have hne1 : u c ≠ u c₀ := fun h => hu₀_nin (by simp [← h, huc_mem])
      have hne2 : u c ≠ w c₀ := fun h => hw₀_nin (h ▸ huc_mem)
      simp [pairSwap, hne1, hne2, pairSwap_flatMap_left u w rest hnd_rest hcrest]

lemma pairSwap_flatMap_right {α β : Type*} [DecidableEq α] (u w : β → α) :
    ∀ (cs : List β), (cs.flatMap fun c => [u c, w c]).Nodup →
      ∀ {c : β}, c ∈ cs → pairSwap (cs.flatMap fun d => [u d, w d]) (w c) = u c
  | [], _, _, hc => by cases hc
  | c₀ :: rest, hnd, c, hc => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hnd ⊢
    rcases List.nodup_cons.mp hnd with ⟨hu₀_nin, hnd1⟩
    rcases List.nodup_cons.mp hnd1 with ⟨hw₀_nin, hnd_rest⟩
    have huw₀ : w c₀ ≠ u c₀ := fun h => hu₀_nin (by simp [h])
    rcases List.mem_cons.mp hc with rfl | hcrest
    · simp [pairSwap, huw₀]
    · have hwc_mem : w c ∈ rest.flatMap (fun d => [u d, w d]) :=
        List.mem_flatMap.mpr ⟨c, hcrest, by simp⟩
      have hne1 : w c ≠ u c₀ := fun h => hu₀_nin (by simp [← h, hwc_mem])
      have hne2 : w c ≠ w c₀ := fun h => hw₀_nin (h ▸ hwc_mem)
      simp [pairSwap, hne1, hne2, pairSwap_flatMap_right u w rest hnd_rest hcrest]

/-! ## Section 2: `ChainRel`, `CyclicChain`, `AltCycle`, `AltSeg`, Rotation, and Block Substitution -/

inductive ChainRel {α : Type*} (R : α → α → Prop) : α → List α → Prop
  | nil {a : α} : ChainRel R a []
  | cons {a b : α} {l : List α} : R a b → ChainRel R b l → ChainRel R a (b :: l)

lemma chainRel_cons {α : Type*} {R : α → α → Prop} {a b : α} {l : List α} :
    ChainRel R a (b :: l) ↔ R a b ∧ ChainRel R b l where
  mp h := by cases h with | cons hab hbl => exact ⟨hab, hbl⟩
  mpr := fun ⟨hab, hbl⟩ => ChainRel.cons hab hbl

def CyclicChain {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => False
  | x :: xs => ChainRel R x (xs ++ [x])

lemma chain_snoc {α : Type*} {R : α → α → Prop} :
    ∀ (u : α) (mid : List α) (x y : α),
      ChainRel R u (mid ++ [x]) → R x y → ChainRel R u (mid ++ [x, y])
  | _, [], _, _, h, hxy => by
    rcases chainRel_cons.mp h with ⟨hux, _⟩
    exact ChainRel.cons hux (ChainRel.cons hxy ChainRel.nil)
  | _, m :: ms, x, y, h, hxy => by
    rcases chainRel_cons.mp h with ⟨hum, hms⟩
    exact ChainRel.cons hum (chain_snoc m ms x y hms hxy)

lemma CyclicChain.rotate1 {α : Type*} {R : α → α → Prop} {x : α} {xs : List α}
    (h : CyclicChain R (x :: xs)) : CyclicChain R (xs ++ [x]) := by
  cases xs with
  | nil => exact h
  | cons y ys =>
    simp only [CyclicChain, List.cons_append] at h ⊢
    rcases chainRel_cons.mp h with ⟨hxy, hrest⟩
    simpa [List.append_assoc] using chain_snoc y ys x y hrest hxy

def rotateSteps {α : Type*} : ℕ → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, x :: xs => rotateSteps k (xs ++ [x])

lemma rotateSteps_append {α : Type*} :
    ∀ (pre suf : List α), rotateSteps pre.length (pre ++ suf) = suf ++ pre
  | [], suf => by simp [rotateSteps]
  | x :: xs, suf => by
    simp only [List.length_cons, List.cons_append, rotateSteps]
    have h : (xs ++ suf) ++ [x] = xs ++ (suf ++ [x]) := by simp [List.append_assoc]
    rw [h, rotateSteps_append xs (suf ++ [x])]
    simp [List.append_assoc]

lemma rotateSteps_perm {α : Type*} :
    ∀ (k : ℕ) (l : List α), (rotateSteps k l).Perm l
  | 0, l => List.Perm.refl l
  | _ + 1, [] => List.Perm.refl []
  | k + 1, x :: xs =>
    (rotateSteps_perm k (xs ++ [x])).trans (List.perm_append_singleton x xs)

lemma CyclicChain.rotateSteps {α : Type*} {R : α → α → Prop} :
    ∀ (k : ℕ) {l : List α}, CyclicChain R l → CyclicChain R (RuskeySavageProofs.rotateSteps k l)
  | 0, _, h => h
  | _ + 1, [], h => False.elim h
  | k + 1, _ :: _, h => CyclicChain.rotateSteps k h.rotate1

def pairVerts {V : Type*} (l : List (V × V)) : List V :=
  l.flatMap fun p => [p.1, p.2]

lemma pairVerts_perm {V : Type*} {l₁ l₂ : List (V × V)} (h : l₁.Perm l₂) :
    (pairVerts l₁).Perm (pairVerts l₂) :=
  h.flatMap (fun a _ => List.Perm.refl [a.1, a.2])

structure AltCycle {V : Type*} (G : SimpleGraph V) (μ : V → V) where
  pairs : List (V × V)
  pair_eq : ∀ p ∈ pairs, p.2 = μ p.1
  nodup_verts : (pairVerts pairs).Nodup
  mem_verts : ∀ v : V, v ∈ pairVerts pairs
  adj_cycle : CyclicChain (fun p q => G.Adj p.2 q.1) pairs

lemma AltCycle.rotateTo {V : Type*} {G : SimpleGraph V} {μ : V → V}
    (C : AltCycle G μ) {P : V × V → Prop} {p₀ : V × V}
    (hp₀ : p₀ ∈ C.pairs) (hP : P p₀) :
    ∃ (q₀ : V × V) (rest : List (V × V)),
      P q₀ ∧
      ∃ C' : AltCycle G μ, C'.pairs = q₀ :: rest := by
  obtain ⟨pre, suf, heq⟩ := List.append_of_mem hp₀
  let l' := rotateSteps pre.length C.pairs
  have hl'_eq : l' = p₀ :: (suf ++ pre) := by
    dsimp [l']
    rw [heq]
    simpa [List.append_assoc] using rotateSteps_append pre (p₀ :: suf)
  have hperm : l'.Perm C.pairs := rotateSteps_perm pre.length C.pairs
  have hperm_v : (pairVerts l').Perm (pairVerts C.pairs) := pairVerts_perm hperm
  refine ⟨p₀, suf ++ pre, hP, ?_⟩
  refine ⟨{
    pairs := l'
    pair_eq := fun p hp => C.pair_eq p (hperm.subset hp)
    nodup_verts := hperm_v.nodup_iff.mpr C.nodup_verts
    mem_verts := fun v => hperm_v.mem_iff.mpr (C.mem_verts v)
    adj_cycle := C.adj_cycle.rotateSteps pre.length
  }, hl'_eq⟩

structure AltSeg {V : Type*} (G : SimpleGraph V) (μ : V → V) where
  headPair : V × V
  tailPairs : List (V × V)
  pair_eq : ∀ p ∈ headPair :: tailPairs, p.2 = μ p.1
  adj_internal : ChainRel (fun p q => G.Adj p.2 q.1) headPair tailPairs

def AltSeg.pairs {V : Type*} {G : SimpleGraph V} {μ : V → V} (s : AltSeg G μ) : List (V × V) :=
  s.headPair :: s.tailPairs

def AltSeg.first {V : Type*} {G : SimpleGraph V} {μ : V → V} (s : AltSeg G μ) : V :=
  s.headPair.1

def AltSeg.lastPair {V : Type*} {G : SimpleGraph V} {μ : V → V} (s : AltSeg G μ) : V × V :=
  (s.headPair :: s.tailPairs).getLast (List.cons_ne_nil _ _)

def AltSeg.last {V : Type*} {G : SimpleGraph V} {μ : V → V} (s : AltSeg G μ) : V :=
  s.lastPair.2

def AltSeg.verts {V : Type*} {G : SimpleGraph V} {μ : V → V} (s : AltSeg G μ) : List V :=
  pairVerts s.pairs

lemma pairVerts_map_swap_reverse {V : Type*} :
    ∀ (l : List (V × V)), pairVerts ((l.map Prod.swap).reverse) = (pairVerts l).reverse
  | [] => rfl
  | (x, y) :: tl => by
    simp only [List.map_cons, Prod.swap_prod_mk, List.reverse_cons, pairVerts,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ih := pairVerts_map_swap_reverse tl
    dsimp [pairVerts] at ih
    rw [ih]
    simp [List.append_assoc]

lemma chain_prepend_seg {α : Type*} {R : α → α → Prop} :
    ∀ (p : α) (ps : List α) {q : α} {rest : List α},
      ChainRel R p ps →
      R ((p :: ps).getLast (List.cons_ne_nil _ _)) q →
      ChainRel R q rest →
      ChainRel R p (ps ++ q :: rest)
  | _, [], _, _, _, hr, hq => ChainRel.cons hr hq
  | _, p₁ :: ps', q, _, hp, hr, hq => by
    rcases chainRel_cons.mp hp with ⟨hpp₁, hps'⟩
    have hr' : R ((p₁ :: ps').getLast (List.cons_ne_nil _ _)) q := by simpa using hr
    exact ChainRel.cons hpp₁ (chain_prepend_seg p₁ ps' hps' hr' hq)

lemma chainRel_rev_swap {V : Type*} (G : SimpleGraph V) :
    ∀ (p : V × V) (ps : List (V × V)),
      ChainRel (fun a b : V × V => G.Adj a.2 b.1) p ps →
      ∀ (hne : ((p :: ps).map Prod.swap).reverse ≠ []),
        ChainRel (fun a b : V × V => G.Adj a.2 b.1)
          ((((p :: ps).map Prod.swap).reverse).head hne)
          (((p :: ps).map Prod.swap).reverse).tail
  | _, [], _, _ => ChainRel.nil
  | p, q :: qs, h, hne => by
    rcases chainRel_cons.mp h with ⟨hpq, hqs⟩
    let sub := ((q :: qs).map Prod.swap).reverse
    have hsub_ne : sub ≠ [] := by simp [sub]
    have ih := chainRel_rev_swap G q qs hqs hsub_ne
    have hsub_cons : sub.head hsub_ne :: sub.tail = sub := List.cons_head_tail hsub_ne
    have hlast_eq : (sub.head hsub_ne :: sub.tail).getLast (List.cons_ne_nil _ _) = q.swap := by
      have h1 : sub.getLast hsub_ne = q.swap := by simp [sub]
      simpa [hsub_cons] using h1
    have hlink : G.Adj ((sub.head hsub_ne :: sub.tail).getLast (List.cons_ne_nil _ _)).2 (p.swap).1 := by
      rw [hlast_eq]
      exact hpq.symm
    have hcat := chain_prepend_seg (sub.head hsub_ne) sub.tail ih hlink ChainRel.nil
    have hrev_eq : ((p :: q :: qs).map Prod.swap).reverse = sub.head hsub_ne :: (sub.tail ++ [p.swap]) := by
      calc ((p :: q :: qs).map Prod.swap).reverse
          = sub ++ [p.swap] := by simp [sub]
        _ = (sub.head hsub_ne :: sub.tail) ++ [p.swap] := by rw [hsub_cons]
        _ = sub.head hsub_ne :: (sub.tail ++ [p.swap]) := rfl
    have hht : ∀ (l : List (V × V)),
        l = sub.head hsub_ne :: (sub.tail ++ [p.swap]) →
        ∀ (hl : l ≠ []), l.head hl = sub.head hsub_ne ∧ l.tail = sub.tail ++ [p.swap] := by
      rintro _ rfl _
      exact ⟨rfl, rfl⟩
    obtain ⟨hhead, htail⟩ := hht _ hrev_eq hne
    rw [hhead, htail]
    exact hcat

def AltSeg.rev {V : Type*} {G : SimpleGraph V} {μ : V → V}
    (h_symm : ∀ v, μ (μ v) = v) (s : AltSeg G μ) : AltSeg G μ :=
  let revList := ((s.headPair :: s.tailPairs).map Prod.swap).reverse
  have hne : revList ≠ [] := by simp [revList]
  { headPair := revList.head hne
    tailPairs := revList.tail
    pair_eq := by
      intro p hp
      rw [List.cons_head_tail hne] at hp
      have hp' : p ∈ ((s.headPair :: s.tailPairs).map Prod.swap) := List.mem_reverse.mp hp
      rcases List.mem_map.mp hp' with ⟨q, hq, rfl⟩
      have hq_eq : q.2 = μ q.1 := s.pair_eq q hq
      dsimp [Prod.swap]
      rw [hq_eq, h_symm]
    adj_internal := chainRel_rev_swap G s.headPair s.tailPairs s.adj_internal hne }

lemma AltSeg.rev_pairs {V : Type*} {G : SimpleGraph V} {μ : V → V}
    (h_symm : ∀ v, μ (μ v) = v) (s : AltSeg G μ) :
    (s.rev h_symm).pairs = ((s.headPair :: s.tailPairs).map Prod.swap).reverse := by
  dsimp [AltSeg.pairs, AltSeg.rev]
  exact List.cons_head_tail _

lemma AltSeg.rev_first {V : Type*} {G : SimpleGraph V} {μ : V → V}
    (h_symm : ∀ v, μ (μ v) = v) (s : AltSeg G μ) :
    (s.rev h_symm).first = s.last := by
  dsimp [AltSeg.first, AltSeg.rev, AltSeg.last, AltSeg.lastPair]
  rw [List.head_reverse]
  have hgl : ∀ (p : V × V) (ps : List (V × V)),
      (((p :: ps).map Prod.swap).getLast (by simp)).1 =
        ((p :: ps).getLast (List.cons_ne_nil _ _)).2 := by
    intro p ps
    induction ps generalizing p with
    | nil => rfl
    | cons q _ ih => exact ih q
  exact hgl s.headPair s.tailPairs

lemma AltSeg.rev_last {V : Type*} {G : SimpleGraph V} {μ : V → V}
    (h_symm : ∀ v, μ (μ v) = v) (s : AltSeg G μ) :
    (s.rev h_symm).last = s.first := by
  dsimp [AltSeg.last, AltSeg.lastPair, AltSeg.first]
  have hp := s.rev_pairs h_symm
  dsimp [AltSeg.pairs] at hp
  simp only [hp, List.getLast_reverse]
  simp

lemma AltSeg.rev_verts_perm {V : Type*} {G : SimpleGraph V} {μ : V → V}
    (h_symm : ∀ v, μ (μ v) = v) (s : AltSeg G μ) :
    (s.rev h_symm).verts.Perm s.verts := by
  dsimp [AltSeg.verts]
  rw [s.rev_pairs h_symm, pairVerts_map_swap_reverse]
  exact List.reverse_perm _

lemma chain_flatMap_segs {V : Type*} {G : SimpleGraph V} {μ : V → V} :
    ∀ (s : AltSeg G μ) (ss : List (AltSeg G μ)) (s₀ : AltSeg G μ),
      ChainRel (fun a b : AltSeg G μ => G.Adj a.last b.first) s (ss ++ [s₀]) →
      ChainRel (fun p q : V × V => G.Adj p.2 q.1) s.headPair
        (s.tailPairs ++ ss.flatMap AltSeg.pairs ++ [s₀.headPair])
  | s, [], _, h => by
    rcases chainRel_cons.mp h with ⟨hadj, _⟩
    simpa using chain_prepend_seg s.headPair s.tailPairs s.adj_internal hadj ChainRel.nil
  | s, s₁ :: ss', s₀, h => by
    rcases chainRel_cons.mp h with ⟨hadj, hrest⟩
    have ih := chain_flatMap_segs s₁ ss' s₀ hrest
    have h1 := chain_prepend_seg s.headPair s.tailPairs s.adj_internal hadj ih
    simpa [AltSeg.pairs, List.append_assoc] using h1

def AltCycle.ofSegs {V : Type*} {G : SimpleGraph V} {μ : V → V}
    (segs : List (AltSeg G μ))
    (hcyc : CyclicChain (fun a b => G.Adj a.last b.first) segs)
    (hnodup : (segs.flatMap AltSeg.verts).Nodup)
    (hmem : ∀ v : V, v ∈ segs.flatMap AltSeg.verts) : AltCycle G μ := by
  have hverts_eq : pairVerts (segs.flatMap AltSeg.pairs) = segs.flatMap AltSeg.verts := by
    dsimp [pairVerts, AltSeg.verts]
    rw [List.flatMap_assoc]
    rfl
  refine {
    pairs := segs.flatMap AltSeg.pairs
    pair_eq := by
      intro p hp
      rcases List.mem_flatMap.mp hp with ⟨s, _, hps⟩
      exact s.pair_eq p hps
    nodup_verts := hverts_eq ▸ hnodup
    mem_verts := fun v => hverts_eq ▸ hmem v
    adj_cycle := ?_
  }
  cases segs with
  | nil => exact False.elim hcyc
  | cons s₀ ss =>
    dsimp [CyclicChain] at hcyc
    have h := chain_flatMap_segs s₀ ss s₀ hcyc
    simp only [List.flatMap_cons, AltSeg.pairs, List.cons_append, CyclicChain]
    simpa [List.append_assoc] using h

/-! ## Section 3: Base Case `n = 2` (`K_4` over `Q_2`) -/

private def v2 (b0 b1 : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1

private lemma eq_v2 (x : Fin 2 → Bool) : x = v2 (x 0) (x 1) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

lemma fink_base_two (G₂ : SimpleGraph (Fin 2 → Bool))
    (hG₂ : ∀ {u v : Fin 2 → Bool}, G₂.Adj u v ↔ #{i | u i ≠ v i} = 1)
    (μ : (Fin 2 → Bool) → (Fin 2 → Bool))
    (h_irrefl : ∀ v, μ v ≠ v) (h_symm : ∀ v, μ (μ v) = v) :
    Nonempty (AltCycle G₂ μ) := by
  have hmem_all : ∀ (l : List (Fin 2 → Bool)),
      v2 false false ∈ l → v2 false true ∈ l → v2 true false ∈ l → v2 true true ∈ l →
      ∀ v : Fin 2 → Bool, v ∈ l := by
    intro l h00 h01 h10 h11 v
    rw [eq_v2 v]
    cases v 0 <;> cases v 1
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hw := eq_v2 (μ (v2 false false))
  rcases h0 : (μ (v2 false false)) 0 <;> rcases h1 : (μ (v2 false false)) 1
  · exfalso
    rw [h0, h1] at hw
    exact h_irrefl (v2 false false) hw
  · rw [h0, h1] at hw
    have hother : μ (v2 true true) = v2 true false := by
      have hu := eq_v2 (μ (v2 true true))
      rcases u0 : (μ (v2 true true)) 0 <;> rcases u1 : (μ (v2 true true)) 1
      · rw [u0, u1] at hu
        have := congrArg μ hu
        rw [h_symm, hw] at this
        have hbad := congrFun this 0
        dsimp [v2] at hbad
        cases hbad
      · rw [u0, u1] at hu
        have := congrArg μ hu
        have hrev : μ (v2 false true) = v2 false false := by rw [← hw, h_symm]
        rw [h_symm, hrev] at this
        have hbad := congrFun this 0
        dsimp [v2] at hbad
        cases hbad
      · rw [u0, u1] at hu
        exact hu
      · rw [u0, u1] at hu
        exact False.elim (h_irrefl (v2 true true) hu)
    refine ⟨{
      pairs := [(v2 false false, v2 false true), (v2 true true, v2 true false)]
      pair_eq := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact hw.symm
        · rcases List.mem_singleton.mp hp1 with rfl
          exact hother.symm
      nodup_verts := by decide
      mem_verts := hmem_all _ (by decide) (by decide) (by decide) (by decide)
      adj_cycle := by
        dsimp [CyclicChain]
        exact ChainRel.cons (hG₂.mpr (by decide)) (ChainRel.cons (hG₂.mpr (by decide)) ChainRel.nil)
    }⟩
  · rw [h0, h1] at hw
    have hother : μ (v2 true true) = v2 false true := by
      have hu := eq_v2 (μ (v2 true true))
      rcases u0 : (μ (v2 true true)) 0 <;> rcases u1 : (μ (v2 true true)) 1
      · rw [u0, u1] at hu
        have := congrArg μ hu
        rw [h_symm, hw] at this
        have hbad := congrFun this 1
        dsimp [v2] at hbad
        cases hbad
      · rw [u0, u1] at hu
        exact hu
      · rw [u0, u1] at hu
        have := congrArg μ hu
        have hrev : μ (v2 true false) = v2 false false := by rw [← hw, h_symm]
        rw [h_symm, hrev] at this
        have hbad := congrFun this 0
        dsimp [v2] at hbad
        cases hbad
      · rw [u0, u1] at hu
        exact False.elim (h_irrefl (v2 true true) hu)
    refine ⟨{
      pairs := [(v2 false false, v2 true false), (v2 true true, v2 false true)]
      pair_eq := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact hw.symm
        · rcases List.mem_singleton.mp hp1 with rfl
          exact hother.symm
      nodup_verts := by decide
      mem_verts := hmem_all _ (by decide) (by decide) (by decide) (by decide)
      adj_cycle := by
        dsimp [CyclicChain]
        exact ChainRel.cons (hG₂.mpr (by decide)) (ChainRel.cons (hG₂.mpr (by decide)) ChainRel.nil)
    }⟩
  · rw [h0, h1] at hw
    have hother : μ (v2 false true) = v2 true false := by
      have hu := eq_v2 (μ (v2 false true))
      rcases u0 : (μ (v2 false true)) 0 <;> rcases u1 : (μ (v2 false true)) 1
      · rw [u0, u1] at hu
        have := congrArg μ hu
        rw [h_symm, hw] at this
        have hbad := congrFun this 0
        dsimp [v2] at hbad
        cases hbad
      · rw [u0, u1] at hu
        exact False.elim (h_irrefl (v2 false true) hu)
      · rw [u0, u1] at hu
        exact hu
      · rw [u0, u1] at hu
        have := congrArg μ hu
        have hrev : μ (v2 true true) = v2 false false := by rw [← hw, h_symm]
        rw [h_symm, hrev] at this
        have hbad := congrFun this 1
        dsimp [v2] at hbad
        cases hbad
    refine ⟨{
      pairs := [(v2 false false, v2 true true), (v2 false true, v2 true false)]
      pair_eq := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact hw.symm
        · rcases List.mem_singleton.mp hp1 with rfl
          exact hother.symm
      nodup_verts := by decide
      mem_verts := hmem_all _ (by decide) (by decide) (by decide) (by decide)
      adj_cycle := by
        dsimp [CyclicChain]
        exact ChainRel.cons (hG₂.mpr (by decide)) (ChainRel.cons (hG₂.mpr (by decide)) ChainRel.nil)
    }⟩

/-! ## Section 4: Coordinate Splitting, `splitAtCross`, and Inductive Step `n → n + 1` -/

def embed {n : ℕ} (i₀ : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  i₀.insertNth (α := fun _ => Bool) b x

def proj {n : ℕ} (i₀ : Fin (n + 1)) (v : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun j => v (i₀.succAbove j)

@[simp]
lemma embed_same {n : ℕ} (i₀ : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) :
    embed i₀ b x i₀ = b :=
  Fin.insertNth_apply_same (α := fun _ => Bool) i₀ b x

@[simp]
lemma embed_succAbove {n : ℕ} (i₀ : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) (j : Fin n) :
    embed i₀ b x (i₀.succAbove j) = x j :=
  Fin.insertNth_apply_succAbove (α := fun _ => Bool) i₀ b x j

@[simp]
lemma proj_embed {n : ℕ} (i₀ : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) :
    proj i₀ (embed i₀ b x) = x := by
  funext j
  simp [proj]

@[simp]
lemma embed_proj {n : ℕ} (i₀ : Fin (n + 1)) (v : Fin (n + 1) → Bool) :
    embed i₀ (v i₀) (proj i₀ v) = v :=
  Fin.insertNth_self_removeNth i₀ v

lemma embed_injective {n : ℕ} (i₀ : Fin (n + 1)) (b : Bool) :
    Function.Injective (embed i₀ b) := by
  intro x y h
  have := congrArg (proj i₀) h
  simpa using this

lemma embed_false_ne_true {n : ℕ} (i₀ : Fin (n + 1)) (x y : Fin n → Bool) :
    embed i₀ false x ≠ embed i₀ true y := by
  intro h
  have := congrFun h i₀
  simp at this

lemma cube_card_diff_embed {n : ℕ} (i₀ : Fin (n + 1)) (b : Bool) (x y : Fin n → Bool) :
    #{i : Fin (n + 1) | embed i₀ b x i ≠ embed i₀ b y i} = #{j : Fin n | x j ≠ y j} := by
  have hmap : Finset.map ⟨i₀.succAbove, Fin.succAbove_right_injective⟩ {j : Fin n | x j ≠ y j} =
      ({i : Fin (n + 1) | embed i₀ b x i ≠ embed i₀ b y i} : Finset (Fin (n + 1))) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    by_cases hi : i = i₀
    · subst hi
      simp [Fin.succAbove_ne]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [Fin.succAbove_right_injective.eq_iff]
  rw [← hmap, Finset.card_map]

/-- Splits an alternating cycle tail `rest` at cross-pairs `P p.1 = true` into chunks
`(b_start, mid_internal_pairs, a_end)` wrapping back to `a₀`. -/
def splitAtCross {U : Type*} (P : U → Bool) (a₀ : U) :
    U → List (U × U) → List (U × List (U × U) × U)
  | b, [] => [(b, [], a₀)]
  | b, p :: tl =>
    if P p.1 then
      (b, [], p.1) :: splitAtCross P a₀ p.2 tl
    else
      match splitAtCross P a₀ p.2 tl with
      | [] => [(b, [p], a₀)]
      | (_, mid, a') :: more => (b, p :: mid, a') :: more

def chunkVerts {U : Type*} (c : U × List (U × U) × U) : List U :=
  [c.1] ++ pairVerts c.2.1 ++ [c.2.2]

def chunkEnds {U : Type*} (c : U × List (U × U) × U) : List U :=
  [c.1, c.2.2]

lemma splitAtCross_ne_nil_and_head {U : Type*} (P : U → Bool) (a₀ : U) :
    ∀ (b : U) (rest : List (U × U)),
      ∃ (mid : List (U × U)) (a' : U) (more : List (U × List (U × U) × U)),
        splitAtCross P a₀ b rest = (b, mid, a') :: more
  | b, [] => ⟨[], a₀, [], rfl⟩
  | b, p :: tl => by
    dsimp [splitAtCross]
    split_ifs with hP
    · exact ⟨[], p.1, splitAtCross P a₀ p.2 tl, rfl⟩
    · obtain ⟨mid, a', more, heq⟩ := splitAtCross_ne_nil_and_head P a₀ p.2 tl
      rw [heq]
      exact ⟨p :: mid, a', more, rfl⟩

lemma splitAtCross_flatMap_verts {U : Type*} (P : U → Bool) (a₀ : U) :
    ∀ (b : U) (rest : List (U × U)),
      (splitAtCross P a₀ b rest).flatMap chunkVerts = b :: pairVerts rest ++ [a₀]
  | b, [] => rfl
  | b, p :: tl => by
    dsimp [splitAtCross]
    split_ifs with hP
    · simp only [List.flatMap_cons, chunkVerts, pairVerts, List.flatMap_nil]
      rw [splitAtCross_flatMap_verts P a₀ p.2 tl]
      simp [pairVerts]
    · obtain ⟨mid, a', more, heq⟩ := splitAtCross_ne_nil_and_head P a₀ p.2 tl
      have ih := splitAtCross_flatMap_verts P a₀ p.2 tl
      rw [heq] at ih ⊢
      simp only [List.flatMap_cons, chunkVerts] at ih ⊢
      have ih_tail : pairVerts mid ++ [a'] ++ List.flatMap chunkVerts more = pairVerts tl ++ [a₀] := by
        simpa [List.append_assoc] using (List.cons.inj ih).2
      dsimp [pairVerts] at ih_tail ⊢
      simpa [List.append_assoc] using congrArg (fun l => b :: p.1 :: p.2 :: l) ih_tail

private lemma splitAtCross_props_aux {U : Type*} (R : U → U → Prop) (P : U → Bool)
    (a₀ : U) (ha₀ : P a₀ = true) :
    ∀ (b : U) (rest : List (U × U)) (p_prev : U × U),
      p_prev.2 = b →
      (∀ p ∈ rest, P p.2 = P p.1) →
      ChainRel (fun p q : U × U => R p.2 q.1) p_prev (rest ++ [(a₀, a₀)]) →
      ∀ (mid₀ : List (U × U)) (a₀' : U) (more₀ : List (U × List (U × U) × U)),
        splitAtCross P a₀ b rest = (b, mid₀, a₀') :: more₀ →
        (P a₀' = true ∧
          (∀ q ∈ mid₀, P q.1 = false ∧ P q.2 = false) ∧
          ChainRel (fun p q : U × U => R p.2 q.1) (b, b) (mid₀ ++ [(a₀', a₀')])) ∧
        (∀ c ∈ more₀,
          P c.1 = true ∧
          P c.2.2 = true ∧
          (∀ q ∈ c.2.1, P q.1 = false ∧ P q.2 = false) ∧
          ChainRel (fun p q : U × U => R p.2 q.1) (c.1, c.1) (c.2.1 ++ [(c.2.2, c.2.2)]))
  | b, [], p_prev, hp2, _, hch, mid₀, a₀', more₀, heq => by
    dsimp [splitAtCross] at heq
    injection heq with hhead htail
    injection hhead with _ hrest
    injection hrest with hmid ha'
    subst htail; subst hmid; subst ha'
    rcases chainRel_cons.mp hch with ⟨hr, _⟩
    rw [hp2] at hr
    exact ⟨⟨ha₀, by simp, ChainRel.cons hr ChainRel.nil⟩, by simp⟩
  | b, p :: tl, p_prev, hp2, hPsym, hch, mid₀, a₀', more₀, heq => by
    rcases chainRel_cons.mp hch with ⟨hr_head, hch_tl⟩
    rw [hp2] at hr_head
    have hPsym_p : P p.2 = P p.1 := hPsym p (by simp)
    have hPsym_tl : ∀ q ∈ tl, P q.2 = P q.1 := fun q hq => hPsym q (by simp [hq])
    obtain ⟨mid₁, a₁', more₁, heq₁⟩ := splitAtCross_ne_nil_and_head P a₀ p.2 tl
    have ih := splitAtCross_props_aux R P a₀ ha₀ p.2 tl p rfl hPsym_tl hch_tl mid₁ a₁' more₁ heq₁
    dsimp [splitAtCross] at heq
    split_ifs at heq with hP
    · injection heq with hhead htail
      injection hhead with _ hrest
      injection hrest with hmid ha'
      subst hmid; subst ha'; subst htail
      rw [heq₁]
      have hp2_t : P p.2 = true := by rw [hPsym_p, hP]
      refine ⟨⟨hP, by simp, ChainRel.cons hr_head ChainRel.nil⟩, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmore
      · exact ⟨hp2_t, ih.1.1, ih.1.2.1, ih.1.2.2⟩
      · exact ih.2 c hmore
    · rw [heq₁] at heq
      injection heq with hhead htail
      injection hhead with _ hrest
      injection hrest with hmid ha'
      subst hmid; subst ha'; subst htail
      have hPf : P p.1 = false := Bool.eq_false_iff.mpr hP
      have hP2f : P p.2 = false := by rw [hPsym_p, hPf]
      refine ⟨⟨ih.1.1, ?_, ?_⟩, ih.2⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq1
        · exact ⟨hPf, hP2f⟩
        · exact ih.1.2.1 q hq1
      · simp only [List.cons_append]
        have hmid_ch : ChainRel (fun x y : U × U => R x.2 y.1) p (mid₁ ++ [(a₁', a₁')]) := by
          cases mid₁ with
          | nil =>
            rcases chainRel_cons.mp ih.1.2.2 with ⟨hr1, _⟩
            exact ChainRel.cons hr1 ChainRel.nil
          | cons m ms =>
            rcases chainRel_cons.mp ih.1.2.2 with ⟨hr1, hms⟩
            exact ChainRel.cons hr1 hms
        exact ChainRel.cons hr_head hmid_ch

lemma splitAtCross_props {U : Type*} (R : U → U → Prop) (P : U → Bool) (a₀ : U) (ha₀ : P a₀ = true)
    (b : U) (hb : P b = true) (rest : List (U × U))
    (hPsym : ∀ p ∈ rest, P p.2 = P p.1)
    (hch : ChainRel (fun p q : U × U => R p.2 q.1) (a₀, b) (rest ++ [(a₀, a₀)])) :
    ∀ c ∈ splitAtCross P a₀ b rest,
      P c.1 = true ∧
      P c.2.2 = true ∧
      (∀ q ∈ c.2.1, P q.1 = false ∧ P q.2 = false) ∧
      ChainRel (fun p q : U × U => R p.2 q.1) (c.1, c.1) (c.2.1 ++ [(c.2.2, c.2.2)]) := by
  obtain ⟨mid₀, a₀', more₀, heq⟩ := splitAtCross_ne_nil_and_head P a₀ b rest
  have haux := splitAtCross_props_aux R P a₀ ha₀ b rest (a₀, b) rfl hPsym hch mid₀ a₀' more₀ heq
  rw [heq]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hmore
  · exact ⟨hb, haux.1.1, haux.1.2.1, haux.1.2.2⟩
  · exact haux.2 c hmore

lemma flatMap_chunkEnds_sublist_verts {U : Type*} :
    ∀ (cs : List (U × List (U × U) × U)),
      (cs.flatMap chunkEnds).Sublist (cs.flatMap chunkVerts)
  | [] => List.Sublist.slnil
  | c :: cs => by
    simp only [List.flatMap_cons]
    have h1 : (chunkEnds c).Sublist (chunkVerts c) := by
      dsimp [chunkEnds, chunkVerts]
      exact List.Sublist.cons_cons c.1 (List.sublist_append_right (pairVerts c.2.1) [c.2.2])
    exact h1.append (flatMap_chunkEnds_sublist_verts cs)

lemma map_fst_sublist_chunkEnds {U : Type*} :
    ∀ (cs : List (U × List (U × U) × U)),
      (cs.map Prod.fst).Sublist (cs.flatMap chunkEnds)
  | [] => List.Sublist.slnil
  | c :: cs => by
    simp only [List.map_cons, List.flatMap_cons, chunkEnds, List.cons_append, List.nil_append]
    exact List.Sublist.cons_cons c.1 (List.Sublist.cons c.2.2 (map_fst_sublist_chunkEnds cs))

lemma chain_embed_seg {n : ℕ} (G : ∀ k, SimpleGraph (Fin k → Bool))
    (hG : ∀ {k} {u v : Fin k → Bool}, (G k).Adj u v ↔ #{i | u i ≠ v i} = 1)
    (i₀ : Fin (n + 1)) (u₁ w₁ : Fin n → Bool) :
    ∀ (p₀ : (Fin n → Bool) × (Fin n → Bool)) (mid : List ((Fin n → Bool) × (Fin n → Bool)))
      (a' : Fin n → Bool),
      ChainRel (fun p q => (G n).Adj p.2 q.1) p₀ (mid ++ [(a', a')]) →
      ChainRel (fun P Q => (G (n + 1)).Adj P.2 Q.1)
        (embed i₀ true u₁, embed i₀ false p₀.2)
        ((mid.map fun p => (embed i₀ false p.1, embed i₀ false p.2)) ++
          [(embed i₀ false a', embed i₀ true w₁)])
  | p₀, [], a', h => by
    rcases chainRel_cons.mp h with ⟨hadj, _⟩
    have hadj' : (G (n + 1)).Adj (embed i₀ false p₀.2) (embed i₀ false a') := by
      rw [hG, cube_card_diff_embed, ← hG]
      exact hadj
    exact ChainRel.cons hadj' ChainRel.nil
  | p₀, q :: qs, a', h => by
    rcases chainRel_cons.mp h with ⟨hadj, hrest⟩
    have hadj' : (G (n + 1)).Adj (embed i₀ false p₀.2) (embed i₀ false q.1) := by
      rw [hG, cube_card_diff_embed, ← hG]
      exact hadj
    have ih := chain_embed_seg G hG i₀ q.1 w₁ q qs a' hrest
    simp only [List.map_cons, List.cons_append]
    cases qs with
    | nil =>
      rcases chainRel_cons.mp ih with ⟨hlast, _⟩
      exact ChainRel.cons hadj' (ChainRel.cons hlast ChainRel.nil)
    | cons q₂ qs' =>
      rcases chainRel_cons.mp ih with ⟨h1, h2⟩
      exact ChainRel.cons hadj' (ChainRel.cons h1 h2)

lemma perm_interleave_append {α : Type*} {l a₁ b₁ a₂ b₂ : List α}
    (h1 : l.Perm ((a₁ ++ b₁) ++ (a₂ ++ b₂))) :
    l.Perm ((a₁ ++ a₂) ++ (b₁ ++ b₂)) := by
  refine h1.trans ?_
  simp only [List.append_assoc]
  refine List.Perm.append_left a₁ ?_
  rw [← List.append_assoc b₁ a₂ b₂, ← List.append_assoc a₂ b₁ b₂]
  exact List.perm_append_comm.append_right b₂

/-- The main inductive step `n → n + 1` (`n ≥ 2`) of Fink's (2007) theorem. -/
lemma fink_step (G : ∀ k, SimpleGraph (Fin k → Bool))
    (hG : ∀ {k} {u v : Fin k → Bool}, (G k).Adj u v ↔ #{i | u i ≠ v i} = 1)
    (n : ℕ) (hn : 2 ≤ n)
    (ih : ∀ (μ' : (Fin n → Bool) → (Fin n → Bool)),
      (∀ x, μ' x ≠ x) → (∀ x, μ' (μ' x) = x) → Nonempty (AltCycle (G n) μ'))
    (μ : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool))
    (h_irrefl : ∀ v, μ v ≠ v) (h_symm : ∀ v, μ (μ v) = v) :
    Nonempty (AltCycle (G (n + 1)) μ) := by
  -- 1. Choose splitting coordinate `i₀` where `z₀ = (fun _ => false)` and `μ z₀` differ
  let z₀ : Fin (n + 1) → Bool := fun _ => false
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin (n + 1), μ z₀ i₀ ≠ z₀ i₀ :=
    Function.ne_iff.mp (h_irrefl z₀)
  have hz₀_true : μ z₀ i₀ = true := by
    have hz : z₀ i₀ = false := rfl
    rw [hz] at hi₀_ne
    rcases h : μ z₀ i₀ with _ | _
    · exact False.elim (hi₀_ne h)
    · rfl
  let e₀ : (Fin n → Bool) → (Fin (n + 1) → Bool) := embed i₀ false
  let e₁ : (Fin n → Bool) → (Fin (n + 1) → Bool) := embed i₀ true
  let π : (Fin (n + 1) → Bool) → (Fin n → Bool) := proj i₀
  have hμ_inj : Function.Injective μ := Function.Involutive.injective h_symm
  -- 2. Cross-vertices `S₀` on `V_false` and evenness
  let isCross₀ : (Fin n → Bool) → Bool := fun x => (μ (e₀ x)) i₀
  let x_zero : Fin n → Bool := fun _ => false
  have he₀_zero : e₀ x_zero = z₀ := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [e₀, z₀]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [e₀, x_zero, z₀]
  have hx_zero_cross : isCross₀ x_zero = true := by
    dsimp [isCross₀]
    rw [he₀_zero, hz₀_true]
  let S₀ : Finset (Fin n → Bool) := Finset.univ.filter (fun x => isCross₀ x = true)
  let T₀ : Finset (Fin n → Bool) := Finset.univ.filter (fun x => ¬ (isCross₀ x = true))
  have hT₀_even : Even T₀.card := by
    refine even_card_of_fpf_involution T₀.card T₀ (fun x => π (μ (e₀ x))) rfl ?_
    intro x hx
    have hxf : (μ (e₀ x)) i₀ = false := by
      have h1 : ¬ (isCross₀ x = true) := (Finset.mem_filter.mp hx).2
      exact Bool.eq_false_iff.mpr h1
    have he₀_π : e₀ (π (μ (e₀ x))) = μ (e₀ x) := by
      have := embed_proj i₀ (μ (e₀ x))
      simpa [e₀, π, hxf] using this
    refine ⟨?_, ?_, ?_⟩
    · simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and, isCross₀]
      rw [he₀_π, h_symm]
      simp [e₀]
    · rw [he₀_π, h_symm]
      simp [π, e₀]
    · intro heq
      have := congrArg e₀ heq
      rw [he₀_π] at this
      exact h_irrefl (e₀ x) this
  have hS₀_even : Even S₀.card := by
    have hdisj : Disjoint S₀ T₀ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S₀, T₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hx2 hx1
    have hunion : S₀ ∪ T₀ = Finset.univ := by
      ext x
      simp only [Finset.mem_union, S₀, T₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em (isCross₀ x = true))
    have hsum : S₀.card + T₀.card = Fintype.card (Fin n → Bool) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hall : Even (S₀.card + T₀.card) := by
      rw [hsum]
      exact even_card_bool_vec n hn
    rcases hall with ⟨k₁, hk₁⟩
    rcases hT₀_even with ⟨k₂, hk₂⟩
    exact ⟨k₁ - k₂, by omega⟩
  let sList₀ : List (Fin n → Bool) := S₀.toList
  have hsList₀_nd : sList₀.Nodup := S₀.nodup_toList
  have hsList₀_ev : Even sList₀.length := by simpa [sList₀, Finset.length_toList] using hS₀_even
  have hsList₀_mem : ∀ x, x ∈ sList₀ ↔ isCross₀ x = true := by
    intro x
    simp [sList₀, S₀]
  -- 3. Auxiliary involution `μ₀` on `V_false` and IH call `C₀`
  let μ₀ : (Fin n → Bool) → (Fin n → Bool) :=
    fun x => if isCross₀ x then pairSwap sList₀ x else π (μ (e₀ x))
  have hμ₀_cross : ∀ x, isCross₀ (μ₀ x) = isCross₀ x := by
    intro x
    dsimp [μ₀]
    by_cases hx : isCross₀ x = true
    · rw [ite_eq_left hx, hx]
      have hmem : pairSwap sList₀ x ∈ sList₀ :=
        pairSwap_mem sList₀ hsList₀_ev ((hsList₀_mem x).mpr hx)
      exact (hsList₀_mem _).mp hmem
    · rw [ite_eq_right hx]
      have hxf : (μ (e₀ x)) i₀ = false := Bool.eq_false_iff.mpr hx
      have he₀_π : e₀ (π (μ (e₀ x))) = μ (e₀ x) := by
        have := embed_proj i₀ (μ (e₀ x))
        simpa [e₀, π, hxf] using this
      rw [Bool.eq_false_iff.mpr hx]
      dsimp [isCross₀]
      rw [he₀_π, h_symm]
      simp [e₀]
  have hμ₀_irrefl : ∀ x, μ₀ x ≠ x := by
    intro x
    dsimp [μ₀]
    by_cases hx : isCross₀ x = true
    · rw [ite_eq_left hx]
      exact pairSwap_ne sList₀ hsList₀_nd hsList₀_ev ((hsList₀_mem x).mpr hx)
    · rw [ite_eq_right hx]
      have hxf : (μ (e₀ x)) i₀ = false := Bool.eq_false_iff.mpr hx
      have he₀_π : e₀ (π (μ (e₀ x))) = μ (e₀ x) := by
        have := embed_proj i₀ (μ (e₀ x))
        simpa [e₀, π, hxf] using this
      intro heq
      have := congrArg e₀ heq
      rw [he₀_π] at this
      exact h_irrefl (e₀ x) this
  have hμ₀_symm : ∀ x, μ₀ (μ₀ x) = x := by
    intro x
    have hcr := hμ₀_cross x
    by_cases hx : isCross₀ x = true
    · have hy : isCross₀ (μ₀ x) = true := by rw [hcr, hx]
      have h1 : μ₀ x = pairSwap sList₀ x := ite_eq_left hx
      have h2 : μ₀ (μ₀ x) = pairSwap sList₀ (μ₀ x) := ite_eq_left hy
      rw [h2, h1]
      exact pairSwap_invol sList₀ hsList₀_nd hsList₀_ev ((hsList₀_mem x).mpr hx)
    · have hy : ¬ (isCross₀ (μ₀ x) = true) := by rw [hcr]; exact hx
      have h1 : μ₀ x = π (μ (e₀ x)) := ite_eq_right hx
      have h2 : μ₀ (μ₀ x) = π (μ (e₀ (μ₀ x))) := ite_eq_right hy
      have hxf : (μ (e₀ x)) i₀ = false := Bool.eq_false_iff.mpr hx
      have he₀_π : e₀ (π (μ (e₀ x))) = μ (e₀ x) := by
        have := embed_proj i₀ (μ (e₀ x))
        simpa [e₀, π, hxf] using this
      rw [h2, h1, he₀_π, h_symm]
      simp [π, e₀]
  obtain ⟨C₀_raw⟩ := ih μ₀ hμ₀_irrefl hμ₀_symm
  -- 4. Rotate `C₀_raw` to start at an `S₀`-pair `(a₀, b₀)`
  obtain ⟨p_witness, hp_wit_mem, hp_wit_cross⟩ :
      ∃ p ∈ C₀_raw.pairs, isCross₀ p.1 = true := by
    have hmem := C₀_raw.mem_verts x_zero
    dsimp [pairVerts] at hmem
    rcases List.mem_flatMap.mp hmem with ⟨p, hp_in, hp_xy⟩
    refine ⟨p, hp_in, ?_⟩
    have hp_eq : p.2 = μ₀ p.1 := C₀_raw.pair_eq p hp_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_xy
    rcases hp_xy with h1 | h2
    · rw [← h1]; exact hx_zero_cross
    · rw [← hμ₀_cross p.1, ← hp_eq, ← h2, hx_zero_cross]
  obtain ⟨⟨a₀, b₀⟩, rest₀, ha₀_cross, C₀, hC₀_pairs⟩ :=
    C₀_raw.rotateTo (P := fun p => isCross₀ p.1 = true) hp_wit_mem hp_wit_cross
  dsimp at ha₀_cross
  have hb₀_eq : b₀ = μ₀ a₀ := C₀.pair_eq (a₀, b₀) (by rw [hC₀_pairs]; simp)
  have hb₀_cross : isCross₀ b₀ = true := by rw [hb₀_eq, hμ₀_cross, ha₀_cross]
  have hrest₀_Psym : ∀ p ∈ rest₀, isCross₀ p.2 = isCross₀ p.1 := by
    intro p hp
    have hp_eq : p.2 = μ₀ p.1 := C₀.pair_eq p (by rw [hC₀_pairs]; simp [hp])
    rw [hp_eq, hμ₀_cross]
  -- 5. Split `C₀` into alternating chunks across `V_false`
  let chunks := splitAtCross isCross₀ a₀ b₀ rest₀
  have hchunks_verts_eq : chunks.flatMap chunkVerts = b₀ :: pairVerts rest₀ ++ [a₀] :=
    splitAtCross_flatMap_verts isCross₀ a₀ b₀ rest₀
  have hC₀_verts_eq : pairVerts C₀.pairs = a₀ :: (b₀ :: pairVerts rest₀) := by
    rw [hC₀_pairs]
    rfl
  have hchunks_verts_perm : (chunks.flatMap chunkVerts).Perm (pairVerts C₀.pairs) := by
    rw [hchunks_verts_eq, hC₀_verts_eq]
    simpa [List.cons_append] using (List.perm_append_singleton a₀ (b₀ :: pairVerts rest₀))
  have hchunks_verts_nd : (chunks.flatMap chunkVerts).Nodup :=
    hchunks_verts_perm.nodup_iff.mpr C₀.nodup_verts
  have hchunks_verts_mem : ∀ x : Fin n → Bool, x ∈ chunks.flatMap chunkVerts :=
    fun x => hchunks_verts_perm.mem_iff.mpr (C₀.mem_verts x)
  have hC₀_chain : ChainRel (fun p q : (Fin n → Bool) × (Fin n → Bool) => (G n).Adj p.2 q.1)
      (a₀, b₀) (rest₀ ++ [(a₀, a₀)]) := by
    have hcyc := C₀.adj_cycle
    rw [hC₀_pairs] at hcyc
    dsimp [CyclicChain] at hcyc
    have h1 : ∀ (u : (Fin n → Bool) × (Fin n → Bool)) (l : List ((Fin n → Bool) × (Fin n → Bool))),
        ChainRel (fun p q : (Fin n → Bool) × (Fin n → Bool) => (G n).Adj p.2 q.1) u (l ++ [(a₀, b₀)]) →
        ChainRel (fun p q : (Fin n → Bool) × (Fin n → Bool) => (G n).Adj p.2 q.1) u (l ++ [(a₀, a₀)]) := by
      intro u l
      induction l generalizing u with
      | nil =>
        intro h
        rcases chainRel_cons.mp h with ⟨hr, _⟩
        exact ChainRel.cons hr ChainRel.nil
      | cons m ms ih_l =>
        intro h
        rcases chainRel_cons.mp h with ⟨hr, hms⟩
        exact ChainRel.cons hr (ih_l m hms)
    exact h1 (a₀, b₀) rest₀ hcyc
  have hchunks_props :=
    splitAtCross_props (G n).Adj isCross₀ a₀ ha₀_cross b₀ hb₀_cross rest₀ hrest₀_Psym hC₀_chain
  -- 6. Push chunk endpoints across `M` into `V_true`
  let crossMap : (Fin n → Bool) → (Fin n → Bool) := fun x => π (μ (e₀ x))
  have hcrossMap_e₁ : ∀ {x}, isCross₀ x = true → e₁ (crossMap x) = μ (e₀ x) := by
    intro x hx
    have := embed_proj i₀ (μ (e₀ x))
    dsimp [isCross₀] at hx
    simpa [e₁, crossMap, π, hx] using this
  let uOf : (Fin n → Bool) × List ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool) → (Fin n → Bool) :=
    fun c => crossMap c.1
  let wOf : (Fin n → Bool) × List ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool) → (Fin n → Bool) :=
    fun c => crossMap c.2.2
  let sList₀' := chunks.flatMap chunkEnds
  have hsList₀'_nd : sList₀'.Nodup :=
    hchunks_verts_nd.sublist (flatMap_chunkEnds_sublist_verts chunks)
  have hchunks_nd : chunks.Nodup :=
    List.Nodup.of_map Prod.fst (hsList₀'_nd.sublist (map_fst_sublist_chunkEnds chunks))
  have hsList₀'_mem : ∀ x, x ∈ sList₀' ↔ isCross₀ x = true := by
    intro x
    constructor
    · intro hx
      rcases List.mem_flatMap.mp hx with ⟨c, hc, hxc⟩
      have hp := hchunks_props c hc
      simp only [chunkEnds, List.mem_cons, List.not_mem_nil, or_false] at hxc
      rcases hxc with rfl | rfl
      · exact hp.1
      · exact hp.2.1
    · intro hx
      have hmem := hchunks_verts_mem x
      rcases List.mem_flatMap.mp hmem with ⟨c, hc, hxc⟩
      have hp := hchunks_props c hc
      dsimp [chunkVerts] at hxc
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hxc
      rcases hxc with rfl | hmid_or_end
      · exact List.mem_flatMap.mpr ⟨c, hc, by simp [chunkEnds]⟩
      · rcases hmid_or_end with hmid | rfl
        · dsimp [pairVerts] at hmid
          rcases List.mem_flatMap.mp hmid with ⟨q, hq, hxq⟩
          obtain ⟨hq1, hq2⟩ := hp.2.2.1 q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq
          rcases hxq with rfl | rfl
          · rw [hq1] at hx; cases hx
          · rw [hq2] at hx; cases hx
        · exact List.mem_flatMap.mpr ⟨c, hc, by simp [chunkEnds]⟩
  let sList₁ : List (Fin n → Bool) := chunks.flatMap (fun c => [uOf c, wOf c])
  have hsList₁_eq_map : sList₁ = sList₀'.map crossMap := by
    dsimp [sList₁, sList₀', chunkEnds, uOf, wOf]
    rw [List.map_flatMap]
    rfl
  have hsList₁_nd : sList₁.Nodup := by
    rw [hsList₁_eq_map]
    refine List.Nodup.map_on ?_ hsList₀'_nd
    intro x hx y hy hxy
    have h1 := hcrossMap_e₁ ((hsList₀'_mem x).mp hx)
    have h2 := hcrossMap_e₁ ((hsList₀'_mem y).mp hy)
    have he₁ : e₁ (crossMap x) = e₁ (crossMap y) := congrArg e₁ hxy
    rw [h1, h2] at he₁
    exact embed_injective i₀ false (hμ_inj he₁)
  have hsList₁_ev : Even sList₁.length := even_length_flatMap_pair uOf wOf chunks
  let isCross₁ : (Fin n → Bool) → Bool := fun z => !((μ (e₁ z)) i₀)
  have hsList₁_mem : ∀ z, z ∈ sList₁ ↔ isCross₁ z = true := by
    intro z
    rw [hsList₁_eq_map, List.mem_map]
    constructor
    · rintro ⟨x, hx_in, rfl⟩
      have hx_cr : isCross₀ x = true := (hsList₀'_mem x).mp hx_in
      dsimp [isCross₁]
      rw [hcrossMap_e₁ hx_cr, h_symm]
      simp [e₀]
    · intro hz
      have hzf : (μ (e₁ z)) i₀ = false := by
        dsimp [isCross₁] at hz
        cases h : (μ (e₁ z)) i₀
        · rfl
        · rw [h] at hz; cases hz
      let x := π (μ (e₁ z))
      have he₀_x : e₀ x = μ (e₁ z) := by
        have := embed_proj i₀ (μ (e₁ z))
        simpa [e₀, x, π, hzf] using this
      have hx_cr : isCross₀ x = true := by
        dsimp [isCross₀]
        rw [he₀_x, h_symm]
        simp [e₁]
      refine ⟨x, (hsList₀'_mem x).mpr hx_cr, ?_⟩
      dsimp [crossMap]
      rw [he₀_x, h_symm]
      simp [π, e₁]
  -- 7. Auxiliary involution `μ₁` on `V_true` and IH call `C₁`
  let μ₁ : (Fin n → Bool) → (Fin n → Bool) :=
    fun z => if isCross₁ z then pairSwap sList₁ z else π (μ (e₁ z))
  have hμ₁_cross : ∀ z, isCross₁ (μ₁ z) = isCross₁ z := by
    intro z
    dsimp [μ₁]
    by_cases hz : isCross₁ z = true
    · rw [ite_eq_left hz, hz]
      have hmem : pairSwap sList₁ z ∈ sList₁ :=
        pairSwap_mem sList₁ hsList₁_ev ((hsList₁_mem z).mpr hz)
      exact (hsList₁_mem _).mp hmem
    · rw [ite_eq_right hz]
      have hzt : (μ (e₁ z)) i₀ = true := by
        dsimp [isCross₁] at hz
        cases h : (μ (e₁ z)) i₀
        · simp [h] at hz
        · rfl
      have he₁_π : e₁ (π (μ (e₁ z))) = μ (e₁ z) := by
        have := embed_proj i₀ (μ (e₁ z))
        simpa [e₁, π, hzt] using this
      rw [Bool.eq_false_iff.mpr hz]
      dsimp [isCross₁]
      rw [he₁_π, h_symm]
      simp [e₁]
  have hμ₁_irrefl : ∀ z, μ₁ z ≠ z := by
    intro z
    dsimp [μ₁]
    by_cases hz : isCross₁ z = true
    · rw [ite_eq_left hz]
      exact pairSwap_ne sList₁ hsList₁_nd hsList₁_ev ((hsList₁_mem z).mpr hz)
    · rw [ite_eq_right hz]
      have hzt : (μ (e₁ z)) i₀ = true := by
        dsimp [isCross₁] at hz
        cases h : (μ (e₁ z)) i₀
        · simp [h] at hz
        · rfl
      have he₁_π : e₁ (π (μ (e₁ z))) = μ (e₁ z) := by
        have := embed_proj i₀ (μ (e₁ z))
        simpa [e₁, π, hzt] using this
      intro heq
      have := congrArg e₁ heq
      rw [he₁_π] at this
      exact h_irrefl (e₁ z) this
  have hμ₁_symm : ∀ z, μ₁ (μ₁ z) = z := by
    intro z
    have hcr := hμ₁_cross z
    by_cases hz : isCross₁ z = true
    · have hy : isCross₁ (μ₁ z) = true := by rw [hcr, hz]
      have h1 : μ₁ z = pairSwap sList₁ z := ite_eq_left hz
      have h2 : μ₁ (μ₁ z) = pairSwap sList₁ (μ₁ z) := ite_eq_left hy
      rw [h2, h1]
      exact pairSwap_invol sList₁ hsList₁_nd hsList₁_ev ((hsList₁_mem z).mpr hz)
    · have hy : ¬ (isCross₁ (μ₁ z) = true) := by rw [hcr]; exact hz
      have h1 : μ₁ z = π (μ (e₁ z)) := ite_eq_right hz
      have h2 : μ₁ (μ₁ z) = π (μ (e₁ (μ₁ z))) := ite_eq_right hy
      have hzt : (μ (e₁ z)) i₀ = true := by
        dsimp [isCross₁] at hz
        cases h : (μ (e₁ z)) i₀
        · simp [h] at hz
        · rfl
      have he₁_π : e₁ (π (μ (e₁ z))) = μ (e₁ z) := by
        have := embed_proj i₀ (μ (e₁ z))
        simpa [e₁, π, hzt] using this
      rw [h2, h1, he₁_π, h_symm]
      simp [π, e₁]
  obtain ⟨C₁⟩ := ih μ₁ hμ₁_irrefl hμ₁_symm
  -- 8. Build `AltSeg (G (n + 1)) μ` for each chunk `c ∈ chunks`
  have hsegOf : ∀ (c : (Fin n → Bool) × List ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool))
      (hc : c ∈ chunks),
      ∃ s : AltSeg (G (n + 1)) μ,
        s.first = e₁ (uOf c) ∧
        s.last = e₁ (wOf c) ∧
        s.verts.Perm ([e₁ (uOf c), e₁ (wOf c)] ++ (chunkVerts c).map e₀) := by
    intro c hc
    obtain ⟨hc1_cr, hc2_cr, hmid_f, hmid_ch⟩ := hchunks_props c hc
    let headP : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) := (e₁ (uOf c), e₀ c.1)
    let tailPs : List ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)) :=
      (c.2.1.map fun p => (e₀ p.1, e₀ p.2)) ++ [(e₀ c.2.2, e₁ (wOf c))]
    have hpair_eq : ∀ P ∈ headP :: tailPs, P.2 = μ P.1 := by
      intro P hP
      simp only [headP, tailPs, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hP
      rcases hP with rfl | hmid_or_end
      · dsimp [uOf]
        rw [hcrossMap_e₁ hc1_cr, h_symm]
      · rcases hmid_or_end with ⟨q, hq_in, rfl⟩ | rfl
        · have hq_C₀ : q ∈ C₀.pairs := by
            have hmem_split : ∀ (b : Fin n → Bool) (r : List ((Fin n → Bool) × (Fin n → Bool)))
                (ch : (Fin n → Bool) × List ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool)),
                ch ∈ splitAtCross isCross₀ a₀ b r → ∀ q' ∈ ch.2.1, q' ∈ r := by
              intro b r
              induction r generalizing b with
              | nil =>
                intro ch hch q' hq'
                dsimp [splitAtCross] at hch
                rcases List.mem_singleton.mp hch with rfl
                cases hq'
              | cons p' tl ih_r =>
                intro ch hch q' hq'
                dsimp [splitAtCross] at hch
                split_ifs at hch with hP
                · rcases List.mem_cons.mp hch with rfl | hmore
                  · cases hq'
                  · exact List.mem_cons_of_mem p' (ih_r p'.2 ch hmore q' hq')
                · obtain ⟨m', a'', mr', heq'⟩ := splitAtCross_ne_nil_and_head isCross₀ a₀ p'.2 tl
                  rw [heq'] at hch
                  rcases List.mem_cons.mp hch with rfl | hmore
                  · rcases List.mem_cons.mp hq' with rfl | hq''
                    · simp
                    · refine List.mem_cons_of_mem p' (ih_r p'.2 (p'.2, m', a'') ?_ q' hq'')
                      rw [heq']; simp
                  · refine List.mem_cons_of_mem p' (ih_r p'.2 ch ?_ q' hq')
                    rw [heq']; exact List.mem_cons_of_mem _ hmore
            have hq_rest : q ∈ rest₀ := hmem_split b₀ rest₀ c hc q hq_in
            rw [hC₀_pairs]
            exact List.mem_cons_of_mem _ hq_rest
          have hq_μ₀ : q.2 = μ₀ q.1 := C₀.pair_eq q hq_C₀
          have hq1_f : isCross₀ q.1 = false := (hmid_f q hq_in).1
          have hq1_not : ¬ (isCross₀ q.1 = true) := by simp [hq1_f]
          have hμ₀_val : μ₀ q.1 = π (μ (e₀ q.1)) := ite_eq_right hq1_not
          have he₀_π : e₀ (π (μ (e₀ q.1))) = μ (e₀ q.1) := by
            have := embed_proj i₀ (μ (e₀ q.1))
            dsimp [isCross₀] at hq1_f
            simpa [e₀, π, hq1_f] using this
          rw [hq_μ₀, hμ₀_val, he₀_π]
        · dsimp [wOf]
          exact hcrossMap_e₁ hc2_cr
    have hadj_int : ChainRel (fun P Q => (G (n + 1)).Adj P.2 Q.1) headP tailPs :=
      chain_embed_seg G hG i₀ (uOf c) (wOf c) (c.1, c.1) c.2.1 c.2.2 hmid_ch
    let seg : AltSeg (G (n + 1)) μ :=
      { headPair := headP
        tailPairs := tailPs
        pair_eq := hpair_eq
        adj_internal := hadj_int }
    have hlast : seg.last = e₁ (wOf c) := by
      dsimp [AltSeg.last, AltSeg.lastPair, seg, headP, tailPs]
      have hget : ∀ (x : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool))
          (l : List ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)))
          (y : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)),
          (x :: (l ++ [y])).getLast (List.cons_ne_nil _ _) = y := by
        intro x l y
        induction l generalizing x with
        | nil => rfl
        | cons m ms ih_l => exact ih_l m
      rw [hget]
    have hperm_v : seg.verts.Perm ([e₁ (uOf c), e₁ (wOf c)] ++ (chunkVerts c).map e₀) := by
      have hmid_eq : pairVerts (c.2.1.map fun p => (e₀ p.1, e₀ p.2)) = (pairVerts c.2.1).map e₀ := by
        dsimp [pairVerts]
        induction c.2.1 with
        | nil => rfl
        | cons p ps ih_ps => simp [ih_ps]
      have hverts_calc : seg.verts =
          e₁ (uOf c) :: ((chunkVerts c).map e₀ ++ [e₁ (wOf c)]) := by
        dsimp [AltSeg.verts, AltSeg.pairs, seg, headP, tailPs, chunkVerts, pairVerts] at hmid_eq ⊢
        simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
          List.map_append, List.map_cons, List.map_nil]
        rw [hmid_eq]
        simp [List.append_assoc]
      rw [hverts_calc]
      simp only [List.cons_append, List.nil_append]
      refine List.Perm.cons (e₁ (uOf c)) ?_
      exact List.perm_append_singleton (e₁ (wOf c)) ((chunkVerts c).map e₀)
    exact ⟨seg, rfl, hlast, hperm_v⟩
  -- 9. Expand every pair `p ∈ C₁.pairs` into an `AltSeg (G (n + 1)) μ`
  let matchChunk : (Fin n → Bool) →
      (Fin n → Bool) × List ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool) → Bool :=
    fun z c => (z == uOf c) || (z == wOf c)
  have huw_disj : ∀ {c₁ c₂}, c₁ ∈ chunks → c₂ ∈ chunks →
      ({uOf c₁, wOf c₁} : Set (Fin n → Bool)) ∩ {uOf c₂, wOf c₂} ≠ ∅ → c₁ = c₂ := by
    intro c₁ c₂ hc₁ hc₂ hne
    obtain ⟨z, hz₁, hz₂⟩ := Set.nonempty_iff_ne_empty.mpr hne
    by_contra hdiff
    have hdisj_list : ∀ (cs : List ((Fin n → Bool) × List ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool))),
        cs.Nodup →
        (cs.flatMap fun d => [uOf d, wOf d]).Nodup →
        ∀ {d₁ d₂}, d₁ ∈ cs → d₂ ∈ cs → d₁ ≠ d₂ →
          ∀ x, ¬ ((x = uOf d₁ ∨ x = wOf d₁) ∧ (x = uOf d₂ ∨ x = wOf d₂)) := by
      intro cs
      induction cs with
      | nil => intros _ _ _ _ hd₁; cases hd₁
      | cons d₀ ds ih_cs =>
        intro hnd_cs hnd_fl d₁ d₂ hd₁ hd₂ hne_d x ⟨hx1, hx2⟩
        simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hnd_fl
        rcases List.nodup_cons.mp hnd_cs with ⟨_, hnd_ds⟩
        rcases List.nodup_cons.mp hnd_fl with ⟨hu₀_nin, hnd_fl1⟩
        rcases List.nodup_cons.mp hnd_fl1 with ⟨hw₀_nin, hnd_fl_ds⟩
        have hin_ds : ∀ {d}, d ∈ ds → (x = uOf d ∨ x = wOf d) →
            x ∈ ds.flatMap (fun e => [uOf e, wOf e]) := by
          intro d hd hxd
          refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
          rcases hxd with rfl | rfl <;> simp
        have hnot_d₀ : x ∈ ds.flatMap (fun e => [uOf e, wOf e]) → ¬ (x = uOf d₀ ∨ x = wOf d₀) := by
          intro hxin hxd₀
          rcases hxd₀ with rfl | rfl
          · exact hu₀_nin (List.mem_cons_of_mem _ hxin)
          · exact hw₀_nin hxin
        rcases List.mem_cons.mp hd₁ with rfl | hd₁_ds
        · rcases List.mem_cons.mp hd₂ with rfl | hd₂_ds
          · exact hne_d rfl
          · exact hnot_d₀ (hin_ds hd₂_ds hx2) hx1
        · rcases List.mem_cons.mp hd₂ with rfl | hd₂_ds
          · exact hnot_d₀ (hin_ds hd₁_ds hx1) hx2
          · exact ih_cs hnd_ds hnd_fl_ds hd₁_ds hd₂_ds hne_d x ⟨hx1, hx2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁ hz₂
    exact hdisj_list chunks hchunks_nd hsList₁_nd hc₁ hc₂ hdiff z ⟨hz₁, hz₂⟩
  have huw_ne : ∀ {c}, c ∈ chunks → uOf c ≠ wOf c := by
    intro c hc heq
    have h1 := pairSwap_flatMap_left uOf wOf chunks hsList₁_nd hc
    have hne := pairSwap_ne sList₁ hsList₁_nd hsList₁_ev
      (List.mem_flatMap.mpr ⟨c, hc, by simp⟩ : uOf c ∈ sList₁)
    exact hne (by simpa [sList₁, heq] using h1)
  have hfind_eq_iff : ∀ {z : Fin n → Bool} {c},
      chunks.find? (matchChunk z) = some c ↔ c ∈ chunks ∧ (z = uOf c ∨ z = wOf c) := by
    intro z c
    constructor
    · intro h
      have hc : c ∈ chunks := List.mem_of_find?_eq_some h
      have hm : matchChunk z c = true := List.find?_some h
      dsimp [matchChunk] at hm
      simp only [Bool.or_eq_true, beq_iff_eq] at hm
      exact ⟨hc, hm⟩
    · rintro ⟨hc, hz_uw⟩
      have hex : ∃ c', chunks.find? (matchChunk z) = some c' := by
        rcases h : chunks.find? (matchChunk z) with _ | c'
        · exfalso
          have hnone := List.find?_eq_none.mp h c hc
          dsimp [matchChunk] at hnone
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnone
          rcases hz_uw with rfl | rfl
          · exact hnone.1 rfl
          · exact hnone.2 rfl
        · exact ⟨c', rfl⟩
      obtain ⟨c', hc'_find⟩ := hex
      have hc'_in : c' ∈ chunks := List.mem_of_find?_eq_some hc'_find
      have hm' : matchChunk z c' = true := List.find?_some hc'_find
      dsimp [matchChunk] at hm'
      simp only [Bool.or_eq_true, beq_iff_eq] at hm'
      have heq_c : c' = c := by
        refine huw_disj hc'_in hc ?_
        refine Set.nonempty_iff_ne_empty.mp ⟨z, ?_, ?_⟩ <;> simp [hm', hz_uw]
      rw [heq_c] at hc'_find
      exact hc'_find
  have hfind_none_iff : ∀ {z : Fin n → Bool},
      chunks.find? (matchChunk z) = none ↔ isCross₁ z = false := by
    intro z
    constructor
    · intro hnone
      by_cases hcr : isCross₁ z = true
      · exfalso
        have hmem : z ∈ sList₁ := (hsList₁_mem z).mpr hcr
        rcases List.mem_flatMap.mp hmem with ⟨c, hc, hzc⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzc
        have hsome := (hfind_eq_iff (z := z) (c := c)).mpr ⟨hc, hzc⟩
        rw [hnone] at hsome
        cases hsome
      · exact Bool.eq_false_iff.mpr hcr
    · intro hcr_f
      rcases h : chunks.find? (matchChunk z) with _ | c
      · rfl
      · exfalso
        obtain ⟨hc, hz_uw⟩ := hfind_eq_iff.mp h
        have hmem : z ∈ sList₁ := List.mem_flatMap.mpr ⟨c, hc, by rcases hz_uw with rfl | rfl <;> simp⟩
        have hcr_t : isCross₁ z = true := (hsList₁_mem z).mp hmem
        rw [hcr_f] at hcr_t
        cases hcr_t
  -- Construct expanded segment for every `p ∈ C₁.pairs`
  have hexpand_exists : ∀ (p : (Fin n → Bool) × (Fin n → Bool)),
      p ∈ C₁.pairs →
      ∃ s : AltSeg (G (n + 1)) μ,
        s.first = e₁ p.1 ∧
        s.last = e₁ p.2 ∧
        s.verts.Perm
          ([e₁ p.1, e₁ p.2] ++
            (match chunks.find? (matchChunk p.1) with
              | none => []
              | some c => (chunkVerts c).map e₀)) := by
    intro p hp_in
    have hp_eq : p.2 = μ₁ p.1 := C₁.pair_eq p hp_in
    rcases hfind : chunks.find? (matchChunk p.1) with _ | c
    · have hcr_f : isCross₁ p.1 = false := hfind_none_iff.mp hfind
      have hcr_not : ¬ (isCross₁ p.1 = true) := by simp [hcr_f]
      have hμ₁_val : μ₁ p.1 = π (μ (e₁ p.1)) := ite_eq_right hcr_not
      have hzt : (μ (e₁ p.1)) i₀ = true := by
        dsimp [isCross₁] at hcr_f
        cases h : (μ (e₁ p.1)) i₀
        · simp [h] at hcr_f
        · rfl
      have he₁_p2 : e₁ p.2 = μ (e₁ p.1) := by
        rw [hp_eq, hμ₁_val]
        have := embed_proj i₀ (μ (e₁ p.1))
        simpa [e₁, π, hzt] using this
      let s1 : AltSeg (G (n + 1)) μ :=
        { headPair := (e₁ p.1, e₁ p.2)
          tailPairs := []
          pair_eq := by
            intro q hq
            rcases List.mem_singleton.mp hq with rfl
            exact he₁_p2
          adj_internal := ChainRel.nil }
      exact ⟨s1, rfl, rfl, by simp [AltSeg.verts, AltSeg.pairs, s1, pairVerts]⟩
    · obtain ⟨hc_in, hp1_uw⟩ := hfind_eq_iff.mp hfind
      have hcr_t : isCross₁ p.1 = true :=
        (hsList₁_mem p.1).mp (List.mem_flatMap.mpr ⟨c, hc_in, by rcases hp1_uw with h | h <;> simp [h]⟩)
      have hμ₁_val : μ₁ p.1 = pairSwap sList₁ p.1 := ite_eq_left hcr_t
      obtain ⟨sc, hsc_first, hsc_last, hsc_perm⟩ := hsegOf c hc_in
      rcases hp1_uw with hp1_u | hp1_w
      · have hp2_w : p.2 = wOf c := by
          rw [hp_eq, hμ₁_val, hp1_u]
          exact pairSwap_flatMap_left uOf wOf chunks hsList₁_nd hc_in
        refine ⟨sc, ?_, ?_, ?_⟩
        · rw [hsc_first, hp1_u]
        · rw [hsc_last, hp2_w]
        · rw [hp1_u, hp2_w]
          exact hsc_perm
      · have hp2_u : p.2 = uOf c := by
          rw [hp_eq, hμ₁_val, hp1_w]
          exact pairSwap_flatMap_right uOf wOf chunks hsList₁_nd hc_in
        refine ⟨sc.rev h_symm, ?_, ?_, ?_⟩
        · rw [sc.rev_first h_symm, hsc_last, hp1_w]
        · rw [sc.rev_last h_symm, hsc_first, hp2_u]
        · rw [hp1_w, hp2_u]
          refine (sc.rev_verts_perm h_symm).trans (hsc_perm.trans ?_)
          refine List.Perm.append_right _ ?_
          exact List.Perm.swap _ _ []
  choose expandFn hexpandFn using hexpand_exists
  let segs : List (AltSeg (G (n + 1)) μ) :=
    C₁.pairs.attach.map (fun x => expandFn x.1 x.2)
  -- 10. Check boundary `CyclicChain` on `segs`
  have hsegs_cyc : CyclicChain (fun a b => (G (n + 1)).Adj a.last b.first) segs := by
    have haux_cyc :
        ∀ (att : List {x // x ∈ C₁.pairs}),
          att.map Subtype.val = C₁.pairs →
          CyclicChain (fun a b => (G (n + 1)).Adj a.last b.first)
            (att.map (fun x => expandFn x.1 x.2)) := by
      intro att hatt_val
      cases att with
      | nil =>
        have hC₁_cyc := C₁.adj_cycle
        rw [← hatt_val] at hC₁_cyc
        exact False.elim hC₁_cyc
      | cons x₀ xs =>
        have hC₁_cyc := C₁.adj_cycle
        rw [← hatt_val] at hC₁_cyc
        simp only [List.map_cons, CyclicChain] at hC₁_cyc ⊢
        have hchain_map :
            ∀ (q_cur : {x // x ∈ C₁.pairs}) (qs : List {x // x ∈ C₁.pairs}),
              ChainRel (fun p q : (Fin n → Bool) × (Fin n → Bool) => (G n).Adj p.2 q.1)
                q_cur.1 (qs.map Subtype.val ++ [x₀.1]) →
              ChainRel (fun a b : AltSeg (G (n + 1)) μ => (G (n + 1)).Adj a.last b.first)
                (expandFn q_cur.1 q_cur.2)
                (qs.map (fun x => expandFn x.1 x.2) ++ [expandFn x₀.1 x₀.2]) := by
          intro q_cur qs
          induction qs generalizing q_cur with
          | nil =>
            intro h
            rcases chainRel_cons.mp h with ⟨hadj, _⟩
            have hadj' : (G (n + 1)).Adj (expandFn q_cur.1 q_cur.2).last (expandFn x₀.1 x₀.2).first := by
              rw [(hexpandFn q_cur.1 q_cur.2).2.1, (hexpandFn x₀.1 x₀.2).1]
              dsimp [e₁]
              rw [hG, cube_card_diff_embed, ← hG]
              exact hadj
            exact ChainRel.cons hadj' ChainRel.nil
          | cons q₁ qs' ih_qs =>
            intro h
            simp only [List.map_cons, List.cons_append] at h ⊢
            rcases chainRel_cons.mp h with ⟨hadj, hrest⟩
            have hadj' : (G (n + 1)).Adj (expandFn q_cur.1 q_cur.2).last (expandFn q₁.1 q₁.2).first := by
              rw [(hexpandFn q_cur.1 q_cur.2).2.1, (hexpandFn q₁.1 q₁.2).1]
              dsimp [e₁]
              rw [hG, cube_card_diff_embed, ← hG]
              exact hadj
            exact ChainRel.cons hadj' (ih_qs q₁ hrest)
        exact hchain_map x₀ xs hC₁_cyc
    exact haux_cyc C₁.pairs.attach (List.attach_map_subtype_val C₁.pairs)
  -- 11. Prove `matchedChunks.Perm chunks` and full vertex permutation on `Fin (n + 1) → Bool`
  let matchedChunks := C₁.pairs.filterMap (fun p => chunks.find? (matchChunk p.1))
  have hC₁_pairs_nd : C₁.pairs.Nodup := by
    have hsub : (C₁.pairs.map Prod.fst).Sublist (pairVerts C₁.pairs) := by
      dsimp [pairVerts]
      induction C₁.pairs with
      | nil => exact List.Sublist.slnil
      | cons p ps ih_ps =>
        simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
        exact List.Sublist.cons_cons p.1 (List.Sublist.cons p.2 ih_ps)
    exact List.Nodup.of_map Prod.fst (C₁.nodup_verts.sublist hsub)
  have hmatched_inj : ∀ {p₁ p₂ c}, p₁ ∈ C₁.pairs → p₂ ∈ C₁.pairs →
      chunks.find? (matchChunk p₁.1) = some c →
      chunks.find? (matchChunk p₂.1) = some c → p₁ = p₂ := by
    intro p₁ p₂ c hp₁ hp₂ hf₁ hf₂
    obtain ⟨hc, h1⟩ := hfind_eq_iff.mp hf₁
    obtain ⟨_, h2⟩ := hfind_eq_iff.mp hf₂
    -- Extract pairwise disjointness of `{p₁.1, p₁.2}` and `{p₂.1, p₂.2}` when `p₁ ≠ p₂`
    have hpair_disj : ∀ (l : List ((Fin n → Bool) × (Fin n → Bool))),
        (pairVerts l).Nodup →
        ∀ {q₁ q₂}, q₁ ∈ l → q₂ ∈ l →
          (q₁.1 = q₂.1 ∨ q₁.1 = q₂.2 ∨ q₁.2 = q₂.1) → q₁ = q₂ := by
      intro l
      induction l with
      | nil => intros _ _ _ hq₁; cases hq₁
      | cons q₀ qs ih_l =>
        intro hnd_v q₁ q₂ hq₁ hq₂ hshare
        dsimp [pairVerts] at hnd_v
        simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hnd_v
        rcases List.nodup_cons.mp hnd_v with ⟨hq₀1_nin, hnd_v1⟩
        rcases List.nodup_cons.mp hnd_v1 with ⟨hq₀2_nin, hnd_qs⟩
        have hin_qs : ∀ {q}, q ∈ qs → q.1 ∈ pairVerts qs ∧ q.2 ∈ pairVerts qs := by
          intro q hq
          exact ⟨List.mem_flatMap.mpr ⟨q, hq, by simp⟩, List.mem_flatMap.mpr ⟨q, hq, by simp⟩⟩
        rcases List.mem_cons.mp hq₁ with rfl | hq₁_qs
        · rcases List.mem_cons.mp hq₂ with rfl | hq₂_qs
          · rfl
          · exfalso
            obtain ⟨hm1, hm2⟩ := hin_qs hq₂_qs
            rcases hshare with h | h | h
            · exact hq₀1_nin (List.mem_cons_of_mem _ (h ▸ hm1))
            · exact hq₀1_nin (List.mem_cons_of_mem _ (h ▸ hm2))
            · exact hq₀2_nin (h ▸ hm1)
        · rcases List.mem_cons.mp hq₂ with rfl | hq₂_qs
          · exfalso
            obtain ⟨hm1, hm2⟩ := hin_qs hq₁_qs
            rcases hshare with h | h | h
            · exact hq₀1_nin (List.mem_cons_of_mem _ (h.symm ▸ hm1))
            · exact hq₀2_nin (h.symm ▸ hm1)
            · exact hq₀1_nin (List.mem_cons_of_mem _ (h.symm ▸ hm2))
          · exact ih_l hnd_qs hq₁_qs hq₂_qs hshare
    have hp₁_eq : p₁.2 = μ₁ p₁.1 := C₁.pair_eq p₁ hp₁
    have hp₂_eq : p₂.2 = μ₁ p₂.1 := C₁.pair_eq p₂ hp₂
    rcases h1 with h1u | h1w <;> rcases h2 with h2u | h2w
    · exact hpair_disj C₁.pairs C₁.nodup_verts hp₁ hp₂ (Or.inl (h1u.trans h2u.symm))
    · have hp₁2 : p₁.2 = wOf c := by
        rw [hp₁_eq, h1u]
        have hcr : isCross₁ (uOf c) = true :=
          (hsList₁_mem _).mp (List.mem_flatMap.mpr ⟨c, hc, by simp⟩)
        dsimp [μ₁]; rw [ite_eq_left hcr]
        exact pairSwap_flatMap_left uOf wOf chunks hsList₁_nd hc
      exact hpair_disj C₁.pairs C₁.nodup_verts hp₁ hp₂ (Or.inr (Or.inr (hp₁2.trans h2w.symm)))
    · have hp₂2 : p₂.2 = wOf c := by
        rw [hp₂_eq, h2u]
        have hcr : isCross₁ (uOf c) = true :=
          (hsList₁_mem _).mp (List.mem_flatMap.mpr ⟨c, hc, by simp⟩)
        dsimp [μ₁]; rw [ite_eq_left hcr]
        exact pairSwap_flatMap_left uOf wOf chunks hsList₁_nd hc
      exact hpair_disj C₁.pairs C₁.nodup_verts hp₁ hp₂ (Or.inr (Or.inl (h1w.trans hp₂2.symm)))
    · exact hpair_disj C₁.pairs C₁.nodup_verts hp₁ hp₂ (Or.inl (h1w.trans h2w.symm))
  have hmatched_nd : matchedChunks.Nodup := by
    have haux : ∀ (l : List ((Fin n → Bool) × (Fin n → Bool))),
        l.Nodup → (∀ q ∈ l, q ∈ C₁.pairs) →
        (l.filterMap (fun p => chunks.find? (matchChunk p.1))).Nodup := by
      intro l
      induction l with
      | nil => intros; simp
      | cons q qs ih_l =>
        intro hnd_l hsub_l
        rcases List.nodup_cons.mp hnd_l with ⟨hq_nin, hnd_qs⟩
        have hsub_qs : ∀ x ∈ qs, x ∈ C₁.pairs := fun x hx => hsub_l x (by simp [hx])
        simp only [List.filterMap_cons]
        rcases hfq : chunks.find? (matchChunk q.1) with _ | c
        · exact ih_l hnd_qs hsub_qs
        · refine List.nodup_cons.mpr ⟨?_, ih_l hnd_qs hsub_qs⟩
          intro hc_in
          rcases List.mem_filterMap.mp hc_in with ⟨q', hq'_qs, hfq'⟩
          have heq := hmatched_inj (hsub_l q (by simp)) (hsub_qs q' hq'_qs) hfq hfq'
          exact hq_nin (heq ▸ hq'_qs)
    exact haux C₁.pairs hC₁_pairs_nd (fun _ h => h)
  have hmatched_perm : matchedChunks.Perm chunks := by
    rw [List.perm_ext_iff_of_nodup hmatched_nd hchunks_nd]
    intro c
    constructor
    · intro hc_m
      rcases List.mem_filterMap.mp hc_m with ⟨p, _, hfp⟩
      exact (hfind_eq_iff.mp hfp).1
    · intro hc_in
      have hmem : uOf c ∈ pairVerts C₁.pairs := C₁.mem_verts (uOf c)
      dsimp [pairVerts] at hmem
      rcases List.mem_flatMap.mp hmem with ⟨p, hp_in, hup⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
      refine List.mem_filterMap.mpr ⟨p, hp_in, hfind_eq_iff.mpr ⟨hc_in, ?_⟩⟩
      rcases hup with h1 | h2
      · exact Or.inl h1.symm
      · have hp_eq : p.2 = μ₁ p.1 := C₁.pair_eq p hp_in
        have hp1_eq : p.1 = μ₁ (uOf c) := by
          have := congrArg μ₁ (h2.trans hp_eq)
          rw [hμ₁_symm] at this
          exact this.symm
        have hcr : isCross₁ (uOf c) = true :=
          (hsList₁_mem _).mp (List.mem_flatMap.mpr ⟨c, hc_in, by simp⟩)
        have hμ₁_u : μ₁ (uOf c) = wOf c := by
          dsimp [μ₁]; rw [ite_eq_left hcr]
          exact pairSwap_flatMap_left uOf wOf chunks hsList₁_nd hc_in
        exact Or.inr (hp1_eq.trans hμ₁_u)
  have hsegs_verts_perm :
      (segs.flatMap AltSeg.verts).Perm
        ((pairVerts C₁.pairs).map e₁ ++ (chunks.flatMap chunkVerts).map e₀) := by
    have haux : ∀ (xs : List {x // x ∈ C₁.pairs}),
        ((xs.map (fun x => expandFn x.1 x.2)).flatMap AltSeg.verts).Perm
          ((pairVerts (xs.map Subtype.val)).map e₁ ++
            (((xs.map Subtype.val).filterMap (fun p => chunks.find? (matchChunk p.1))).flatMap chunkVerts).map e₀) := by
      intro xs
      induction xs with
      | nil => exact List.Perm.refl []
      | cons x tl ih_xs =>
        simp only [List.map_cons, List.flatMap_cons]
        have hx_perm := (hexpandFn x.1 x.2).2.2
        rcases hf : chunks.find? (matchChunk x.1.1) with _ | c
        · rw [hf] at hx_perm
          have hint := perm_interleave_append (hx_perm.append ih_xs)
          simpa [pairVerts, List.filterMap_cons, hf] using hint
        · rw [hf] at hx_perm
          have hint := perm_interleave_append (hx_perm.append ih_xs)
          simpa [pairVerts, List.filterMap_cons, hf, List.map_append] using hint
    have h1 := haux C₁.pairs.attach
    rw [List.attach_map_subtype_val] at h1
    refine h1.trans (List.Perm.append_left _ ?_)
    have hflat_perm : ∀ {l₁ l₂ : List ((Fin n → Bool) × List ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool))},
        l₁.Perm l₂ → (l₁.flatMap chunkVerts).Perm (l₂.flatMap chunkVerts) := by
      intro l₁ l₂ hp
      induction hp with
      | nil => exact List.Perm.refl []
      | cons d _ ih_p => exact ih_p.append_left (chunkVerts d)
      | swap d₁ d₂ ds =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (hflat_perm hmatched_perm).map e₀
  have htarget_nd : ((pairVerts C₁.pairs).map e₁ ++ (chunks.flatMap chunkVerts).map e₀).Nodup := by
    rw [List.nodup_append]
    refine ⟨C₁.nodup_verts.map (embed_injective i₀ true),
      hchunks_verts_nd.map (embed_injective i₀ false), ?_⟩
    intro a ha₁ b hb₀ heq
    rcases List.mem_map.mp ha₁ with ⟨z, _, rfl⟩
    rcases List.mem_map.mp hb₀ with ⟨x, _, rfl⟩
    exact embed_false_ne_true i₀ x z heq.symm
  have htarget_mem :
      ∀ v : Fin (n + 1) → Bool,
        v ∈ (pairVerts C₁.pairs).map e₁ ++ (chunks.flatMap chunkVerts).map e₀ := by
    intro v
    rw [List.mem_append]
    have hv := embed_proj i₀ v
    cases hvi : v i₀
    · rw [hvi] at hv
      exact Or.inr (List.mem_map.mpr ⟨π v, hchunks_verts_mem (π v), hv⟩)
    · rw [hvi] at hv
      exact Or.inl (List.mem_map.mpr ⟨π v, C₁.mem_verts (π v), hv⟩)
  exact ⟨AltCycle.ofSegs segs hsegs_cyc
    (hsegs_verts_perm.nodup_iff.mpr htarget_nd)
    (fun v => hsegs_verts_perm.mem_iff.mpr (htarget_mem v))⟩

/-- Universal alternating cycle construction for all `n ≥ 2`. -/
theorem fink_alternating_cycle (G : ∀ k, SimpleGraph (Fin k → Bool))
    (hG : ∀ {k} {u v : Fin k → Bool}, (G k).Adj u v ↔ #{i | u i ≠ v i} = 1) :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (μ : (Fin n → Bool) → (Fin n → Bool)),
        (∀ v, μ v ≠ v) → (∀ v, μ (μ v) = v) → Nonempty (AltCycle (G n) μ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro μ hirr hsym
    exact fink_base_two (G 2) (fun {_ _} => hG) μ hirr hsym
  | succ m hm ih =>
    intro μ hirr hsym
    exact fink_step G hG m hm ih μ hirr hsym

/-! ## Section 5: Converting `AltCycle` to `SimpleGraph.Walk` (`perfect_complete` & `perfect`) -/

def chainWalk {V : Type*} (a : V) :
    ∀ (u : V) (l : List V),
      ChainRel (· ≠ ·) u (l ++ [a]) → (⊤ : SimpleGraph V).Walk u a
  | _, [], h =>
    Walk.cons (show (⊤ : SimpleGraph V).Adj _ _ from (chainRel_cons.mp h).1) Walk.nil
  | _, v :: tl, h =>
    Walk.cons (show (⊤ : SimpleGraph V).Adj _ _ from (chainRel_cons.mp h).1)
      (chainWalk a v tl (chainRel_cons.mp h).2)

lemma chainWalk_support {V : Type*} (a : V) :
    ∀ (u : V) (l : List V) (h : ChainRel (· ≠ ·) u (l ++ [a])),
      (chainWalk a u l h).support = u :: (l ++ [a])
  | _, [], _ => rfl
  | _, v :: tl, _ => by
    simp only [chainWalk, Walk.support_cons, chainWalk_support a v tl]
    rfl

lemma chainWalk_edges {V : Type*} (a : V) :
    ∀ (u : V) (l : List V) (h : ChainRel (· ≠ ·) u (l ++ [a])),
      (chainWalk a u l h).edges =
        List.zipWith (fun x y => s(x, y)) (u :: l) (l ++ [a])
  | _, [], _ => rfl
  | _, v :: tl, _ => by
    simp [chainWalk, Walk.edges_cons, chainWalk_edges a v tl]

lemma edges_of_pairVerts {V : Type*} (G : SimpleGraph V) (μ : V → V)
    (h_irrefl : ∀ v, μ v ≠ v) :
    ∀ (p₀ : V × V) (ps : List (V × V)),
      (∀ p ∈ p₀ :: ps, p.2 = μ p.1) →
      ChainRel (fun p q : V × V => G.Adj p.2 q.1) p₀ (ps ++ [p₀]) →
      ∃ (b : V) (rest : List V) (_ : ChainRel (· ≠ ·) p₀.1 ((b :: rest) ++ [p₀.1])),
        pairVerts (p₀ :: ps) = p₀.1 :: b :: rest ∧
        (∀ p ∈ p₀ :: ps, s(p.1, p.2) ∈
          s(p₀.1, b) :: List.zipWith (fun x y => s(x, y)) (b :: rest) (rest ++ [p₀.1])) ∧
        (∀ e ∈ s(p₀.1, b) :: List.zipWith (fun x y => s(x, y)) (b :: rest) (rest ++ [p₀.1]),
          (∃ p ∈ p₀ :: ps, e = s(p.1, p.2)) ∨ e ∈ G.edgeSet) := by
  intro p₀ ps hpeq hcadj
  have haux : ∀ (q : V × V) (qs : List (V × V)),
      (∀ p ∈ q :: qs, p.2 = μ p.1) →
      ChainRel (fun p r : V × V => G.Adj p.2 r.1) q (qs ++ [p₀]) →
      ChainRel (· ≠ ·) q.2 (pairVerts qs ++ [p₀.1]) ∧
      (∀ p ∈ qs, s(p.1, p.2) ∈
        List.zipWith (fun x y => s(x, y)) (q.2 :: pairVerts qs) (pairVerts qs ++ [p₀.1])) ∧
      (∀ e ∈ List.zipWith (fun x y => s(x, y)) (q.2 :: pairVerts qs) (pairVerts qs ++ [p₀.1]),
        (∃ p ∈ qs, e = s(p.1, p.2)) ∨ e ∈ G.edgeSet) := by
    intro q qs
    induction qs generalizing q with
    | nil =>
      intro _ hch
      rcases chainRel_cons.mp hch with ⟨hadj, _⟩
      refine ⟨ChainRel.cons (G.ne_of_adj hadj) ChainRel.nil, ?_, ?_⟩
      · intro p hp; cases hp
      · intro e he
        dsimp [pairVerts] at he
        rcases List.mem_singleton.mp he with rfl
        exact Or.inr hadj
    | cons q₁ qs' ih_qs =>
      intro hpeq' hch
      rcases chainRel_cons.mp hch with ⟨hadj, hrest⟩
      have hpeq_tail : ∀ p ∈ q₁ :: qs', p.2 = μ p.1 := fun p hp => hpeq' p (by simp [hp])
      obtain ⟨hch_rec, hmem_rec, hsub_rec⟩ := ih_qs q₁ hpeq_tail hrest
      have hq₁_ne : q₁.1 ≠ q₁.2 := by
        have hq1_eq : q₁.2 = μ q₁.1 := hpeq' q₁ (by simp)
        rw [hq1_eq]
        exact (h_irrefl q₁.1).symm
      dsimp [pairVerts]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      refine ⟨ChainRel.cons (G.ne_of_adj hadj) (ChainRel.cons hq₁_ne hch_rec), ?_, ?_⟩
      · intro p hp
        simp only [List.zipWith_cons_cons, List.mem_cons]
        rcases List.mem_cons.mp hp with rfl | hp_tl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hmem_rec p hp_tl))
      · intro e he
        simp only [List.zipWith_cons_cons, List.mem_cons] at he
        rcases he with rfl | rfl | he_tl
        · exact Or.inr hadj
        · exact Or.inl ⟨q₁, by simp, rfl⟩
        · rcases hsub_rec e he_tl with ⟨p, hp, rfl⟩ | hedge
          · exact Or.inl ⟨p, by simp [hp], rfl⟩
          · exact Or.inr hedge
  obtain ⟨hch_tail, hmem_tail, hsub_tail⟩ := haux p₀ ps hpeq hcadj
  have hp₀_ne : p₀.1 ≠ p₀.2 := by
    rw [hpeq p₀ (by simp)]
    exact (h_irrefl p₀.1).symm
  refine ⟨p₀.2, pairVerts ps, ChainRel.cons hp₀_ne hch_tail, rfl, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp_ps
    · simp
    · exact List.mem_cons_of_mem _ (hmem_tail p hp_ps)
  · intro e he
    rcases List.mem_cons.mp he with rfl | he_ps
    · exact Or.inl ⟨p₀, by simp, rfl⟩
    · rcases hsub_tail e he_ps with ⟨p, hp_ps, rfl⟩ | hedge
      · exact Or.inl ⟨p, by simp [hp_ps], rfl⟩
      · exact Or.inr hedge

/-- Complete proof of `RuskeySavage.ruskey_savage.variants.perfect_complete` (Fink 2007). -/
theorem perfect_complete_proof (G : ∀ k, SimpleGraph (Fin k → Bool))
    (hG : ∀ {k} {u v : Fin k → Bool}, (G k).Adj u v ↔ #{i | u i ≠ v i} = 1)
    (n : ℕ) (hn : 2 ≤ n)
    (M : (⊤ : SimpleGraph (Fin n → Bool)).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ (a : Fin n → Bool) (p : (⊤ : SimpleGraph (Fin n → Bool)).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet ∧
        p.edgeSet \ M.edgeSet ⊆ (G n).edgeSet := by
  classical
  have huniq : ∀ v : Fin n → Bool, ∃! w, M.Adj v w := fun v => hM.1 (hM.2 v)
  let μ : (Fin n → Bool) → (Fin n → Bool) := fun v => (huniq v).choose
  have hμ_adj : ∀ v, M.Adj v (μ v) := fun v => (huniq v).choose_spec.1
  have hμ_eq_iff : ∀ u v, M.Adj u v ↔ μ u = v := by
    intro u v
    constructor
    · intro huv
      exact ((huniq u).choose_spec.2 v huv).symm
    · rintro rfl
      exact hμ_adj u
  have hμ_irrefl : ∀ v, μ v ≠ v := fun v h =>
    M.loopless.irrefl v (by simpa [h] using hμ_adj v)
  have hμ_symm : ∀ v, μ (μ v) = v := fun v => (hμ_eq_iff (μ v) v).mp (hμ_adj v).symm
  obtain ⟨C⟩ := fink_alternating_cycle G hG n hn μ hμ_irrefl hμ_symm
  rcases hC_pairs : C.pairs with _ | ⟨p₀, ps⟩
  · have hcyc := C.adj_cycle
    rw [hC_pairs] at hcyc
    exact False.elim hcyc
  · have hpeq : ∀ p ∈ p₀ :: ps, p.2 = μ p.1 := by
      rw [← hC_pairs]; exact C.pair_eq
    have hcadj : ChainRel (fun p q : (Fin n → Bool) × (Fin n → Bool) => (G n).Adj p.2 q.1)
        p₀ (ps ++ [p₀]) := by
      have h := C.adj_cycle
      rw [hC_pairs] at h
      exact h
    obtain ⟨b, rest, hch, hverts_eq, hM_in_edges, hedges_dichot⟩ :=
      edges_of_pairVerts (G n) μ hμ_irrefl p₀ ps hpeq hcadj
    rcases chainRel_cons.mp hch with ⟨hp₀_b_ne, hch_rest⟩
    let tailW : (⊤ : SimpleGraph (Fin n → Bool)).Walk b p₀.1 :=
      chainWalk p₀.1 b rest hch_rest
    let walk : (⊤ : SimpleGraph (Fin n → Bool)).Walk p₀.1 p₀.1 :=
      Walk.cons (show (⊤ : SimpleGraph (Fin n → Bool)).Adj _ _ from hp₀_b_ne) tailW
    -- 1. Prove `walk.IsHamiltonianCycle`
    have hnodup_all : (p₀.1 :: b :: rest).Nodup := by
      rw [← hverts_eq, ← hC_pairs]
      exact C.nodup_verts
    have hmem_all : ∀ v : Fin n → Bool, v ∈ p₀.1 :: b :: rest := by
      intro v
      rw [← hverts_eq, ← hC_pairs]
      exact C.mem_verts v
    have hperm_rot : ((b :: rest) ++ [p₀.1]).Perm (p₀.1 :: b :: rest) :=
      List.perm_append_singleton p₀.1 (b :: rest)
    have htail_supp : walk.tail.support = (b :: rest) ++ [p₀.1] := by
      have hnn : ¬ walk.Nil := by simp [walk]
      rw [Walk.support_tail_of_not_nil walk hnn]
      simp [walk, tailW, chainWalk_support]
    have htail_ham : walk.tail.IsHamiltonian := by
      rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
      refine ⟨Walk.IsPath.mk' ?_, ?_⟩
      · rw [htail_supp]
        exact hperm_rot.nodup_iff.mpr hnodup_all
      · intro w
        rw [htail_supp]
        exact hperm_rot.mem_iff.mpr (hmem_all w)
    have hcard_ge_3 : 3 ≤ Nat.card (Fin n → Bool) := by
      rw [Nat.card_eq_fintype_card]
      have hpow : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      have hc : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      omega
    have hham_cyc : walk.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card.mpr ⟨htail_ham, hcard_ge_3⟩
    -- 2. Characterize `walk.edges`
    have hwalk_edges : walk.edges =
        s(p₀.1, b) :: List.zipWith (fun x y => s(x, y)) (b :: rest) (rest ++ [p₀.1]) := by
      simp [walk, tailW, Walk.edges_cons, chainWalk_edges]
    refine ⟨p₀.1, walk, hham_cyc, ?_, ?_⟩
    · -- `M.edgeSet ⊆ walk.edgeSet`
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : M.Adj u v := he
        have hv_eq : μ u = v := (hμ_eq_iff u v).mp huv
        have hu_mem : u ∈ pairVerts (p₀ :: ps) := by
          rw [← hC_pairs]; exact C.mem_verts u
        dsimp [pairVerts] at hu_mem
        rcases List.mem_flatMap.mp hu_mem with ⟨p, hp_in, hup⟩
        have hp_μ : p.2 = μ p.1 := hpeq p hp_in
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
        rw [Walk.mem_edgeSet, hwalk_edges]
        rcases hup with rfl | rfl
        · rw [← hv_eq, ← hp_μ]
          exact hM_in_edges p hp_in
        · have hv_p1 : v = p.1 := by rw [← hv_eq, hp_μ, hμ_symm]
          have hsym2 : s(p.2, p.1) = s(p.1, p.2) := Sym2.eq_swap
          rw [hv_p1, hsym2]
          exact hM_in_edges p hp_in
    · -- `walk.edgeSet \ M.edgeSet ⊆ (G n).edgeSet`
      rintro e ⟨he_walk, he_not_M⟩
      rw [Walk.mem_edgeSet, hwalk_edges] at he_walk
      rcases hedges_dichot e he_walk with ⟨p, hp_in, rfl⟩ | he_G
      · exfalso
        apply he_not_M
        have hp_μ : μ p.1 = p.2 := (hpeq p hp_in).symm
        exact (hμ_eq_iff p.1 p.2).mpr hp_μ
      · exact he_G

/-- Complete proof of `RuskeySavage.ruskey_savage.variants.perfect` (Kreweras 1996 / Fink 2007). -/
theorem perfect_proof (G : ∀ k, SimpleGraph (Fin k → Bool))
    (hG : ∀ {k} {u v : Fin k → Bool}, (G k).Adj u v ↔ #{i | u i ≠ v i} = 1)
    (n : ℕ) (hn : 2 ≤ n)
    (M : (G n).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ (a : Fin n → Bool) (p : (G n).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet := by
  let M_top : (⊤ : SimpleGraph (Fin n → Bool)).Subgraph :=
    { verts := M.verts
      Adj := M.Adj
      adj_sub := fun h => (show (⊤ : SimpleGraph (Fin n → Bool)).Adj _ _ from (G n).ne_of_adj (M.adj_sub h))
      edge_vert := M.edge_vert
      symm := M.symm }
  have hM_top : M_top.IsPerfectMatching := ⟨hM.1, hM.2⟩
  obtain ⟨a, p, hp_ham, hsub, hdiff⟩ := perfect_complete_proof G hG n hn M_top hM_top
  have hedges : ∀ e ∈ p.edges, e ∈ (G n).edgeSet := by
    intro e he
    have he_set : e ∈ p.edgeSet := Walk.mem_edgeSet.mpr he
    by_cases heM : e ∈ M_top.edgeSet
    · exact M.edgeSet_subset heM
    · exact hdiff ⟨he_set, heM⟩
  refine ⟨a, p.transfer (G n) hedges, hp_ham.transfer hedges, ?_⟩
  intro e he
  rw [Walk.mem_edgeSet, Walk.edges_transfer]
  exact Walk.mem_edgeSet.mp (hsub he)

end RuskeySavageProofs
