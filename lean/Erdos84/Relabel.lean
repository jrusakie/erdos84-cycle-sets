import Erdos84.Defs

/-!
# Relabelling and pinning a cycle
-/

namespace Erdos84

variable {m n : ℕ} {G H : Graph n} {T : Set ℕ}

/-- Padding by isolated vertices preserves precisely the same lengths. -/
theorem spectrum_map {k : ℕ} (G : Graph n) (f : Fin n ↪ Fin k) :
    spectrum (G.map f) = spectrum G := by
  ext l
  constructor
  · rintro ⟨hl, c, hc⟩
    have inRange (i : Fin l) : ∃ v, f v = c i := by
      obtain ⟨u, v, _, hu, _⟩ := (SimpleGraph.map_adj f G _ _).mp (hc i)
      exact ⟨u, hu⟩
    choose d hd using inRange
    have inj : Function.Injective d := by
      intro i j e
      exact c.injective ((hd i).symm.trans ((congrArg f e).trans (hd j)))
    refine ⟨hl, ⟨d, inj⟩, fun i ↦ ?_⟩
    change G.Adj (d i) (d (step i))
    rw [← SimpleGraph.map_adj_apply (f := f), hd, hd]
    exact hc i
  · rintro ⟨hl, c, hc⟩
    exact ⟨hl, c.trans f, fun i ↦ SimpleGraph.map_adj_apply.mpr (hc i)⟩

theorem spectrum_comap (G : Graph n) (σ : Equiv.Perm (Fin n)) :
    spectrum (G.comap σ) = spectrum G := by
  ext k
  constructor
  · rintro ⟨hk, c, hc⟩
    exact ⟨hk, c.trans σ.toEmbedding, fun i ↦ hc i⟩
  · rintro ⟨hk, c, hc⟩
    refine ⟨hk, c.trans σ.symm.toEmbedding, fun i ↦ ?_⟩
    simpa using hc i

theorem EdgeMinimal.permute (h : EdgeMinimal T G) (σ : Equiv.Perm (Fin n)) :
    EdgeMinimal T (G.comap σ) := by
  refine ⟨(spectrum_comap G σ).trans h.1, ?_⟩
  intro H hH sub
  have inv : H.comap σ.symm ≤ G := by
    intro u v e
    simpa using (sub e)
  have fwd := h.2 ((spectrum_comap H σ.symm).trans hH) inv
  intro u v e
  have adj : G.Adj (σ u) (σ v) := e
  simpa using (fwd adj)

/-- Pin a copy of the cyclic list `0, …, m-1` on the first `m` vertices. -/
def Pinned (h : m ≤ n) (G : Graph n) : Prop :=
  Cyclic G (Fin.castLEEmb h)

theorem exists_pinned (h : EdgeMinimal T G) (hm : m ∈ T) (mn : m ≤ n) :
    ∃ H : Graph n, EdgeMinimal T H ∧ Pinned mn H := by
  have hm' : m ∈ spectrum G := h.1.symm ▸ hm
  obtain ⟨_, c, hc⟩ := hm'
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLEEmb mn) c
    (Fin.castLEEmb mn).injective c.injective
  refine ⟨_, h.permute σ, fun i ↦ ?_⟩
  rw [SimpleGraph.comap_adj, hσ, hσ]
  exact hc i

/-- An orientation convention for listing cycles in the SAT encoding. -/
def Oriented [NeZero m] (c : Fin m ↪ Fin n) : Prop :=
  (∀ i, c 0 ≤ c i) ∧ c 1 < c (-1)

/-- The two neighbours of zero are distinct if the cycle has at least three vertices. -/
theorem one_ne_last [NeZero m] (h : 3 ≤ m) : (1 : Fin m) ≠ -1 := by
  have h₁ : (1 : Fin m).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hn : (1 : Fin m) ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_zero, h₁] at this
    contradiction
  intro he
  have := congrArg Fin.val he
  rw [Fin.val_neg, ite_eq_right hn, h₁] at this
  omega

/-- Starting at a least vertex, take the direction with the smaller second entry. -/
theorem exists_oriented [NeZero m] (hm : 3 ≤ m) {c : Fin m ↪ Fin n}
    (hc : Cyclic G c) :
    ∃ d : Fin m ↪ Fin n, Cyclic G d ∧ Oriented d := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image c ⟨0, Finset.mem_univ _⟩
  have ne : c (j + 1) ≠ c (j + -1) := by
    intro he
    exact one_ne_last hm (add_left_cancel (c.injective he))
  rcases ne.lt_or_gt with h | h
  · let d : Fin m ↪ Fin n :=
      ⟨fun i ↦ c (j + i), fun _ _ he ↦ add_left_cancel (c.injective he)⟩
    refine ⟨d, ?_, ?_, h⟩
    · intro i
      change G.Adj (c (j + i)) (c (j + step i))
      simpa only [step_eq, add_assoc] using hc (j + i)
    · intro i
      change c (j + 0) ≤ c (j + i)
      rw [add_zero]
      exact hj _ (Finset.mem_univ _)
  · let d : Fin m ↪ Fin n :=
      ⟨fun i ↦ c (j + -i), fun _ _ he ↦ neg_injective (add_left_cancel (c.injective he))⟩
    refine ⟨d, ?_, ?_, ?_⟩
    · intro i
      change G.Adj (c (j + -i)) (c (j + -(step i)))
      have eq : step (j + -(step i)) = j + -i := by
        simp [step_eq, add_assoc]
      have hnext := hc (j + -(step i))
      rw [eq] at hnext
      exact hnext.symm
    · intro i
      change c (j + -(0 : Fin m)) ≤ c (j + -i)
      rw [neg_zero, add_zero]
      exact hj _ (Finset.mem_univ _)
    · change c (j + -1) < c (j + -(-1))
      rwa [neg_neg]

end Erdos84
