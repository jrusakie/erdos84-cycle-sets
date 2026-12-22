import Erdos84.Encoding

/-!
# Prefix auxiliaries, finite termination, and the final two checks

These are implementation-independent lemmas. They do not assert that a
particular byte stream has been accepted by an external proof checker.
-/

namespace Erdos84

section Lexicographic

variable {ι : Type} [LinearOrder ι]

/-- An equal prefix is tracked only on retained coordinates. -/
def Agree (keep : ι → Prop) (a b : ι → ℕ) (i : ι) : Prop :=
  ∀ j < i, keep j → a j = b j

/-- Prefix guards can enforce comparison on any subsequence obtained by
omitting identically equal coordinates. The equivalence on successive
prefixes also gives a solution of its weaker forward-only direction. -/
theorem prefix_guards (keep : ι → Prop) (a b : ι → ℕ)
    (skip : ∀ i, ¬keep i → a i = b i) (h : toLex b ≤ toLex a) :
    ∃ guard : ι → Prop,
      (∀ i, (∀ j < i, ¬keep j) → guard i) ∧
      (∀ i, keep i → guard i → b i ≤ a i) ∧
      (∀ i k, keep i → i < k → (∀ j, i < j → j < k → ¬keep j) →
        (guard k ↔ guard i ∧ a i = b i)) := by
  refine ⟨Agree keep a b, ?_, ?_, ?_⟩
  · intro i first j hji hj
    exact (first j hji hj).elim
  · intro i _ hi
    apply Pi.apply_le_of_toLex h
    intro j hji
    by_cases hj : keep j
    · exact (hi j hji hj).symm
    · exact (skip j hj).symm
  · intro i k hi hik gap
    constructor
    · intro hk
      exact ⟨fun j hji ↦ hk j (hji.trans hik), hk i hik hi⟩
    · rintro ⟨before, at_i⟩ j hjk hj
      rcases lt_trichotomy j i with lt | eq | gt
      · exact before j lt hj
      · exact eq.symm ▸ at_i
      · exact (gap j gt hjk hj).elim

end Lexicographic

variable {n : ℕ}

/-- If each rejected graph has a cycle that all later graphs omit, the
number of rounds with a model is bounded by the number of labelled graphs. -/
theorem distinct_models {r : ℕ} (W : Fin r → Graph n)
    (eliminated : ∀ i j, i < j → ∃ k, ∃ c : Fin k ↪ Fin n, Cyclic (W i) c ∧ ¬Cyclic (W j) c) :
    Function.Injective W ∧ r ≤ Fintype.card (Graph n) := by
  have ne (i j : Fin r) (lt : i < j) : W i ≠ W j := by
    obtain ⟨k, c, hi, hj⟩ := eliminated i j lt
    intro eq
    exact hj (eq ▸ hi)
  have inj : Function.Injective W := by
    intro i j he
    rcases lt_trichotomy i j with l | e | g
    · exact (ne i j l he).elim
    · exact e
    · exact (ne j i g he.symm).elim
  exact ⟨inj, by simpa using Fintype.card_le_of_injective W inj⟩

/-- Exactness of a proposed family needs witnesses on that family and
refutations for its complement at this order only. A `reject` proof rules
out the conjunction even with all legal cuts available. -/
theorem exact_family (F : Set (Set ℕ))
    (witness : ∀ T ∈ F, ∃ G : Graph n, spectrum G = T)
    (reject : ∀ T ∉ F, (∀ k ∈ T, 3 ≤ k ∧ k ≤ n) →
      ∃ m ∈ T, ∃ mn : m ≤ n, ∀ (G : Graph n) (A : Assignment T n), Clauses T mn G A → ¬Cuts T G) :
    F = Set.range (spectrum (n := n)) := by
  ext T
  refine ⟨witness T, ?_⟩
  rintro ⟨G, rfl⟩
  by_contra hn
  obtain ⟨m, hm, mn, unsat⟩ := reject _ hn (fun _ hk ↦ ⟨hk.1, length_le hk⟩)
  obtain ⟨W, A, ha, hc⟩ := encode ⟨G, rfl⟩ hm mn
  exact unsat W A ha hc

end Erdos84
