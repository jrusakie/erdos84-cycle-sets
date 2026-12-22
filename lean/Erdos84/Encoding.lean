import Erdos84.Extras

/-!
# Semantic correctness of the position encoding

This file uses named predicates for the SAT variables. A simple graph
supplies the unordered edge variables. The statement concerns the
mathematical constraints, independently of variable numbers, clause
serialization, solver implementation and checked data files.
-/

namespace Erdos84

variable {m n : ℕ} {G : Graph n} {T : Set ℕ} {mn : m ≤ n}

/-- Positions, directed consecutive pairs, and used-vertex indicators.
Entries with the distinguished length are ignored. -/
structure Assignment (T : Set ℕ) (n : ℕ) where
  y : ∀ k ∈ T, Fin k → Fin n → Prop
  t : ∀ k ∈ T, Fin k → Fin n → Fin n → Prop
  used : Fin n → Prop

structure Clauses (T : Set ℕ) (mn : m ≤ n) (G : Graph n) (A : Assignment T n) : Prop where
  base : Pinned mn G
  total : ∀ k hk, k ≠ m → ∀ i, ∃ u, A.y k hk i u
  functional : ∀ k hk, k ≠ m → ∀ i u v, A.y k hk i u → A.y k hk i v → u = v
  injective : ∀ k hk, k ≠ m → ∀ i j u, A.y k hk i u → A.y k hk j u → i = j
  transition : ∀ k hk, k ≠ m → ∀ i u v, u ≠ v →
    (A.t k hk i u v ↔ A.y k hk i u ∧ A.y k hk (step i) v)
  edge : ∀ k hk, k ≠ m → ∀ i u v, u ≠ v → A.t k hk i u v → G.Adj u v
  start : ∀ k hk, k ≠ m → ∀ [NeZero k], ∀ i u v, u < v →
    A.y k hk 0 v → ¬A.y k hk i u
  direction : ∀ k hk, k ≠ m → ∀ [NeZero k], ∀ u v, u < v →
    A.y k hk 1 v → ¬A.y k hk (-1) u
  cover : ∀ u v, G.Adj u v → ¬Uses (Fin.castLEEmb mn) u v →
    ∃ k, ∃ hk : k ∈ T, k ≠ m ∧ ∃ i, A.t k hk i u v ∨ A.t k hk i v u
  used : ∀ u, m ≤ u.val → (A.used u ↔ ∃ v, G.Adj u v)
  initial : ∀ a b, m ≤ a.val → a < b → A.used b → A.used a
  order : ∀ a b, m ≤ a.val → a < b → column mn G b ≤ column mn G a
  symmetry : ∀ σ, PreservesPin mn σ → word (G.comap σ) ≤ word G

/-- All legal negative cycle clauses, including the eager constraints. -/
def Cuts (T : Set ℕ) (G : Graph n) : Prop :=
  ∀ k, 3 ≤ k → k ∉ T → ∀ c : Fin k ↪ Fin n, ∃ i, ¬G.Adj (c i) (c (step i))

theorem cuts_iff : Cuts T G ↔ spectrum G ⊆ T := by
  constructor
  · intro h k hk
    by_contra hn
    obtain ⟨hl, c, hc⟩ := hk
    obtain ⟨i, hi⟩ := h k hl hn c
    exact hi (hc i)
  · intro h k hl hn c
    by_contra! hcycle
    exact hn (h ⟨hl, c, hcycle⟩)

/-- Every realizable target admits a simultaneous model of the static
conditions and *all* legal cuts, hence of any subset generated in a run. -/
theorem encode (h : ∃ G : Graph n, spectrum G = T) (hm : m ∈ T) (mn : m ≤ n) :
    ∃ (G : Graph n) (A : Assignment T n), Clauses T mn G A ∧ Cuts T G := by
  obtain ⟨G, C, hG, pin, hc, ho, cov⟩ := normal_form h hm mn
  let A : Assignment T n := {
    y := fun k hk i u ↦ C k hk i = u
    t := fun k hk i u v ↦ C k hk i = u ∧ C k hk (step i) = v
    used := fun u ↦ ∃ v, G.Adj u v }
  refine ⟨G, A, ?_, cuts_iff.mpr hG.minimal.1.subset⟩
  refine ⟨hG.pinned, fun k hk _ i ↦ ⟨C k hk i, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ ↦ Iff.rfl, fun _ _ ha hab ↦ hG.support_prefix ha hab,
    fun _ _ ha hab ↦ hG.column_order ha hab, hG.lex⟩
  · intro k hk _ i u v hu hv
    exact Eq.trans (Eq.symm hu) hv
  · intro k hk _ i j u hi hj
    exact (C k hk).injective (Eq.trans hi (Eq.symm hj))
  · intros
    exact Iff.rfl
  · rintro k hk _ i u v _ ⟨rfl, rfl⟩
    exact hc k hk i
  · rintro k hk hkm inst i u v hlt rfl rfl
    exact hlt.not_ge ((ho k hk hkm).1 i)
  · rintro k hk hkm inst u v hlt rfl rfl
    exact hlt.not_ge (ho k hk hkm).2.le
  · intro u v e hnb
    obtain ⟨k, hk, uses⟩ := (cov u v).mp e
    have ne : k ≠ m := by
      rintro rfl
      rw [pin] at uses
      exact hnb uses
    exact ⟨k, hk, ne, uses⟩

private theorem next_ne {k : ℕ} (h : 3 ≤ k) (i : Fin k) : i ≠ step i := by
  let : NeZero k := ⟨by omega⟩
  intro hi
  rw [step_eq] at hi
  have e : (0 : Fin k) = 1 := add_left_cancel ((add_zero i).trans hi)
  have := congrArg Fin.val e
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
  contradiction

/-- Conversely the position and edge constraints produce all requested
cycles. The assumption on lengths is the input domain of the procedure. -/
theorem decode {A : Assignment T n} (h : Clauses T mn G A)
    (legal : ∀ k ∈ T, 3 ≤ k) : T ⊆ spectrum G := by
  intro k hk
  refine ⟨legal k hk, ?_⟩
  by_cases he : k = m
  · subst k
    exact ⟨_, h.base⟩
  choose c hc using h.total k hk he
  have inj : Function.Injective c := by
    intro i j e
    exact h.injective k hk he i j _ (hc i) (e.symm ▸ hc j)
  refine ⟨⟨c, inj⟩, fun i ↦ ?_⟩
  have diff : c i ≠ c (step i) := fun e ↦ next_ne (legal k hk) i (inj e)
  exact h.edge k hk he i _ _ diff
    ((h.transition k hk he i _ _ diff).mpr ⟨hc i, hc (step i)⟩)

theorem encoding_iff (legal : ∀ k ∈ T, 3 ≤ k) (hm : m ∈ T) (mn : m ≤ n) :
    (∃ G : Graph n, spectrum G = T) ↔
      ∃ (G : Graph n) (A : Assignment T n), Clauses T mn G A ∧ Cuts T G := by
  refine ⟨fun h ↦ encode h hm mn, ?_⟩
  rintro ⟨G, A, h, hc⟩
  exact ⟨G, Set.Subset.antisymm (cuts_iff.mp hc) (decode h legal)⟩

end Erdos84
