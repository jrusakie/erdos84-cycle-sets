import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Prod.Lex
import Mathlib.Order.PiLex

/-!
# Cycle lengths and minimal witnesses

An `m`-cycle is represented by an injective list indexed by `Fin m` with
adjacent consecutive vertices, including the wrap-around pair. We keep
the condition `3 ≤ m` in the definition of the spectrum. In particular
the empty list and traversals of a single edge never contribute a length.
-/

namespace Erdos84

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

variable {m n : ℕ} {G H : Graph n} {T : Set ℕ}

/-- The successor in cyclic order. The argument supplies positivity of `m`. -/
def step (i : Fin m) : Fin m :=
  letI : NeZero m := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  i + 1

theorem step_eq [NeZero m] (i : Fin m) : step i = i + 1 := rfl

def Cyclic (G : Graph n) (c : Fin m ↪ Fin n) : Prop :=
  ∀ i, G.Adj (c i) (c (step i))

def spectrum (G : Graph n) : Set ℕ :=
  {m | 3 ≤ m ∧ ∃ c : Fin m ↪ Fin n, Cyclic G c}

def Uses (c : Fin m ↪ Fin n) (u v : Fin n) : Prop :=
  ∃ i, (c i = u ∧ c (step i) = v) ∨ (c i = v ∧ c (step i) = u)

def EdgeMinimal (T : Set ℕ) (G : Graph n) : Prop :=
  Minimal (fun H ↦ spectrum H = T) G

theorem length_le (hm : m ∈ spectrum G) : m ≤ n := by
  obtain ⟨_, c, _⟩ := hm
  simpa using Fintype.card_le_of_embedding c

theorem spectrum_mono (h : G ≤ H) : spectrum G ⊆ spectrum H := by
  rintro k ⟨hk, c, hc⟩
  exact ⟨hk, c, fun i ↦ h (hc i)⟩

theorem exists_minimal (h : ∃ G : Graph n, spectrum G = T) :
    ∃ G : Graph n, EdgeMinimal T G :=
  (Set.toFinite {G : Graph n | spectrum G = T}).exists_minimal h

private def without (G : Graph n) (u v : Fin n) : Graph n where
  Adj a b := G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  symm := ⟨by
    rintro a b ⟨hab, h⟩
    refine ⟨hab.symm, ?_⟩
    rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact h (.inr ⟨h₂,h₁⟩)
    · exact h (.inl ⟨h₂,h₁⟩)⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Lemma 2. A fixed edge is compulsory for some length, independently
of how representatives of the other lengths are selected. -/
theorem forced_length (h : EdgeMinimal T G) {u v : Fin n} (e : G.Adj u v) :
    ∃ m ∈ T, ∀ c : Fin m ↪ Fin n, Cyclic G c → Uses c u v := by
  classical
  by_contra! hno
  have sub : without G u v ≤ G := fun _ _ he ↦ he.1
  have same : spectrum (without G u v) = T := by
    refine Set.Subset.antisymm ((spectrum_mono sub).trans h.1.subset) ?_
    intro k hk
    obtain ⟨c, hc, havoid⟩ := hno k hk
    have mem : k ∈ spectrum G := h.1.symm ▸ hk
    exact ⟨mem.1, c, fun i ↦ ⟨hc i, fun hi ↦ havoid ⟨i, hi⟩⟩⟩
  exact (h.2 same sub e).2 (.inl ⟨rfl, rfl⟩)

/-- Exact edge coverage by *any* choice of a cycle of each required length. -/
theorem edge_coverage (h : EdgeMinimal T G)
    (C : ∀ m ∈ T, Fin m ↪ Fin n) (valid : ∀ m hm, Cyclic G (C m hm))
    (u v : Fin n) :
    G.Adj u v ↔ ∃ m, ∃ hm : m ∈ T, Uses (C m hm) u v := by
  constructor
  · intro e
    obtain ⟨m, hm, hc⟩ := forced_length h e
    exact ⟨m, hm, hc _ (valid m hm)⟩
  · rintro ⟨m, hm, i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact valid m hm i
    · exact (valid m hm i).symm

end Erdos84
