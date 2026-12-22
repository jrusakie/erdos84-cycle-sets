import Erdos84.Relabel

/-!
# Simultaneous normal form for a cycle-length spectrum

The lexicographic maximisation takes place *after* fixing a distinguished
cycle and minimising under edge deletion. The statement even applies to
permutations that send the distinguished cycle to another copy in the graph.
-/

namespace Erdos84

variable {m n : ℕ} {G H : Graph n} {T : Set ℕ} {mn : m ≤ n}

noncomputable def bit (G : Graph n) (i j : Fin n) : ℕ := by
  classical
  exact if G.Adj i j then 1 else 0

@[simp] theorem bit_eq_one {i j : Fin n} : bit G i j = 1 ↔ G.Adj i j := by
  classical
  simp [bit]

@[simp] theorem bit_eq_zero {i j : Fin n} : bit G i j = 0 ↔ ¬G.Adj i j := by
  classical
  simp [bit]

@[simp] theorem bit_comap (G : Graph n) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    bit (G.comap σ) i j = bit G (σ i) (σ j) := by
  classical
  simp [bit]

abbrev PairIndex (n : ℕ) := Fin n ×ₗ Fin n

/-- Zeroes below and on the diagonal are fixed padding. -/
noncomputable def upper (G : Graph n) (p : PairIndex n) : ℕ :=
  if (ofLex p).1 < (ofLex p).2 then bit G (ofLex p).1 (ofLex p).2 else 0

theorem upper_eq {i j : Fin n} (G : Graph n) (h : i < j) :
    upper G (toLex (i, j)) = bit G i j := by
  simp [upper, h]

noncomputable def word (G : Graph n) : Lex (PairIndex n → ℕ) := toLex (upper G)

structure Normal (T : Set ℕ) (mn : m ≤ n) (G : Graph n) : Prop where
  minimal : EdgeMinimal T G
  pinned : Pinned mn G
  largest : ∀ σ : Equiv.Perm (Fin n), Pinned mn (G.comap σ) → word (G.comap σ) ≤ word G

/-- There is a largest word among the pinned minimal witnesses. -/
theorem exists_normal (h : ∃ G : Graph n, spectrum G = T) (hm : m ∈ T) (mn : m ≤ n) :
    ∃ G : Graph n, Normal T mn G := by
  classical
  obtain ⟨W, hw⟩ := exists_minimal h
  let S := {G : Graph n | EdgeMinimal T G ∧ Pinned mn G}
  have hs : S.Nonempty := exists_pinned hw hm mn
  obtain ⟨G, hG, hmax⟩ := S.toFinite.toFinset.exists_max_image word
    (S.toFinite.toFinset_nonempty.mpr hs)
  obtain ⟨hmin, hpin⟩ : EdgeMinimal T G ∧ Pinned mn G := S.toFinite.mem_toFinset.mp hG
  refine ⟨G, hmin, hpin, fun σ hσ ↦ hmax _ ?_⟩
  exact S.toFinite.mem_toFinset.mpr ⟨hmin.permute σ, hσ⟩

/-- The subgroup condition expressed on the fixed cycle's unordered edges. -/
def PreservesPin (mn : m ≤ n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, Uses (Fin.castLEEmb mn) (σ (Fin.castLEEmb mn i)) (σ (Fin.castLEEmb mn (step i)))

theorem Normal.lex (h : Normal T mn G) (σ : Equiv.Perm (Fin n)) (hp : PreservesPin mn σ) :
    word (G.comap σ) ≤ word G := by
  apply h.largest σ
  intro i
  rw [SimpleGraph.comap_adj]
  obtain ⟨j, (⟨hu, hv⟩ | ⟨hv, hu⟩)⟩ := hp i
  · rw [← hu, ← hv]
    exact h.pinned j
  · rw [← hu, ← hv]
    exact (h.pinned j).symm

/-- On the fixed cycle the map `i ↦ a + i` is a rotation. -/
theorem preserves_rotation [NeZero m] (mn : m ≤ n) (σ : Equiv.Perm (Fin n)) (a : Fin m)
    (h : ∀ i, σ (Fin.castLEEmb mn i) = Fin.castLEEmb mn (a + i)) :
    PreservesPin mn σ := by
  intro i
  rw [h, h]
  exact ⟨a + i, .inl ⟨rfl, by simp only [step_eq, add_assoc]⟩⟩

/-- On the fixed cycle the map `i ↦ a - i` is a reflection. -/
theorem preserves_reflection [NeZero m] (mn : m ≤ n) (σ : Equiv.Perm (Fin n)) (a : Fin m)
    (h : ∀ i, σ (Fin.castLEEmb mn i) = Fin.castLEEmb mn (a - i)) :
    PreservesPin mn σ := by
  intro i
  rw [h, h]
  exact ⟨a - step i, .inr ⟨rfl, by simp [step_eq, sub_eq_add_neg, add_assoc]⟩⟩

/-- With a nonempty index set, the orientation is read starting at zero. -/
def Standard {k : ℕ} (c : Fin k ↪ Fin n) : Prop :=
  ∀ [NeZero k], Oriented c

/-- Lemma 3. All cycle representatives and symmetry conditions hold together.
Here `m` may be any distinguished member of the spectrum. -/
theorem normal_form (h : ∃ G : Graph n, spectrum G = T) (hm : m ∈ T) (mn : m ≤ n) :
    ∃ (G : Graph n) (C : ∀ k ∈ T, Fin k ↪ Fin n),
      Normal T mn G ∧ C m hm = Fin.castLEEmb mn ∧
      (∀ k hk, Cyclic G (C k hk)) ∧
      (∀ k hk, k ≠ m → Standard (C k hk)) ∧
      (∀ u v, G.Adj u v ↔ ∃ k, ∃ hk : k ∈ T, Uses (C k hk) u v) := by
  obtain ⟨G, hG⟩ := exists_normal h hm mn
  have pick (k : ℕ) (hk : k ∈ T) :
      ∃ c : Fin k ↪ Fin n, Cyclic G c ∧ (k ≠ m → Standard c) ∧
        (∀ e : k = m, c = Fin.castLEEmb (e ▸ mn)) := by
    by_cases hkm : k = m
    · subst k
      exact ⟨Fin.castLEEmb mn, hG.pinned, fun hne ↦ (hne rfl).elim, fun _ ↦ rfl⟩
    · have hspec : k ∈ spectrum G := hG.minimal.1.symm ▸ hk
      obtain ⟨h3, c, hc⟩ := hspec
      let : NeZero k := ⟨by omega⟩
      obtain ⟨d, hd, ho⟩ := exists_oriented h3 hc
      exact ⟨d, hd, fun _ _ ↦ ho, fun he ↦ (hkm he).elim⟩
  choose C hC using pick
  have valid k hk := (hC k hk).1
  exact ⟨G, C, hG, (hC m hm).2.2 rfl, valid, fun k hk ↦ (hC k hk).2.1,
    edge_coverage hG.minimal C valid⟩

end Erdos84
