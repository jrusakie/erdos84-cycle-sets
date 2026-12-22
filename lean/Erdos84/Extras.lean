import Erdos84.Normal

/-!
# Consequences of lexicographic maximality for the extra vertices

The two consequences hold for any two ordered extra vertices. They do
not require the two labels to be consecutive.
-/

namespace Erdos84

variable {m n : ℕ} {G H : Graph n} {T : Set ℕ} {mn : m ≤ n}
variable {a b : Fin n}

theorem Normal.swap (h : Normal T mn G) (ha : m ≤ a.val) (hb : m ≤ b.val) :
    word (G.comap (Equiv.swap a b)) ≤ word G := by
  apply h.largest
  have fix (i : Fin m) : Equiv.swap a b (Fin.castLEEmb mn i) = Fin.castLEEmb mn i := by
    have hi : (Fin.castLEEmb mn i).val < m := i.isLt
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  intro i
  rw [SimpleGraph.comap_adj, fix, fix]
  exact h.pinned i

/-- At the first disagreement above two extra vertices, the earlier
vertex must receive the edge. -/
theorem first_difference (hab : a < b) (h : word (G.comap (Equiv.swap a b)) ≤ word G)
    {i : Fin n} (hi : i < a) (prev : ∀ k < i, bit G k a = bit G k b) :
    bit G i b ≤ bit G i a := by
  let σ := Equiv.swap a b
  have fixed (k : Fin n) (hk : k < a) : σ k = k :=
    Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans hab).ne
  have same (k j : Fin n) (hk : k < i) : bit G k (σ j) = bit G k j := by
    by_cases hj : j = a
    · subst j
      simpa [σ] using (prev k hk).symm
    by_cases hj' : j = b
    · subst j
      simpa [σ] using prev k hk
    rw [show σ j = j from Equiv.swap_apply_of_ne_of_ne hj hj']
  have he : ∀ p < toLex (i, a), upper (G.comap σ) p = upper G p := by
    intro p hp
    rcases (Prod.Lex.lt_iff.mp hp) with hk | ⟨hk, hj⟩
    · simp [upper, fixed _ (hk.trans hi), same _ _ hk]
    · simp [upper, hk, fixed _ hi, fixed _ hj]
  have hia := Pi.apply_le_of_toLex (x := upper (G.comap σ)) (y := upper G) h he
  rw [upper_eq _ hi, upper_eq _ hi, bit_comap, fixed _ hi, Equiv.swap_apply_left] at hia
  exact hia

noncomputable def column (mn : m ≤ n) (G : Graph n) (a : Fin n) : Lex (Fin m → ℕ) :=
  toLex fun i ↦ bit G (Fin.castLEEmb mn i) a

/-- The extra columns restricted to the distinguished vertices occur
in weakly decreasing lexicographic order. -/
theorem Normal.column_order (h : Normal T mn G) (ha : m ≤ a.val) (hab : a < b) :
    column mn G b ≤ column mn G a := by
  apply le_of_not_gt
  rintro ⟨i, he, hbad⟩
  have hi : Fin.castLEEmb mn i < a := Nat.lt_of_lt_of_le i.isLt ha
  have prev (k : Fin n) (hk : k < Fin.castLEEmb mn i) : bit G k a = bit G k b := by
    have hk' : k.val < i.val := hk
    exact he ⟨k.val, hk'.trans i.isLt⟩ hk'
  exact hbad.not_ge (first_difference hab (h.swap ha (by omega)) hi prev)

/-- An edge on which two words differ first must occur above the diagonal. -/
private theorem leading_edge (h : word H < word G) :
    ∃ i j : Fin n, i < j ∧ G.Adj i j ∧ ¬H.Adj i j ∧
      ∀ p < toLex (i, j), upper H p = upper G p := by
  obtain ⟨p, hp, hlt⟩ := h
  let i := (ofLex p).1
  let j := (ofLex p).2
  change upper H (toLex (i, j)) < upper G (toLex (i, j)) at hlt
  have hij : i < j := by
    by_contra hn
    simp [upper, hn] at hlt
  rw [upper_eq _ hij, upper_eq _ hij] at hlt
  refine ⟨i, j, hij, ?_, ?_, hp⟩
  · by_contra hn
    rw [bit_eq_zero.mpr hn] at hlt
    omega
  · intro hn
    rw [bit_eq_one.mpr hn] at hlt
    by_cases e : G.Adj i j
    · rw [bit_eq_one.mpr e] at hlt
      omega
    · rw [bit_eq_zero.mpr e] at hlt
      omega

private theorem agree_on_edge {i j : Fin n} (hij : i < j)
    (h : upper H (toLex (i, j)) = upper G (toLex (i, j))) :
    H.Adj i j ↔ G.Adj i j := by
  rw [upper_eq _ hij, upper_eq _ hij] at h
  rw [← bit_eq_one, h, bit_eq_one]

/-- Word equality determines all unordered edges, including those
whose endpoints are presented in the opposite order. -/
theorem word_injective : Function.Injective (word (n := n)) := by
  intro H G he
  have above (i j : Fin n) (hij : i < j) : H.Adj i j ↔ G.Adj i j := by
    exact agree_on_edge hij (congrArg (fun w : Lex (PairIndex n → ℕ) ↦
      ofLex w (toLex (i, j))) he)
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact above i j hij
  · subst j
    simp
  · exact ⟨fun h ↦ ((above j i hij).mp h.symm).symm,
      fun h ↦ ((above j i hij).mpr h.symm).symm⟩

/-- An isolated vertex precedes only isolated vertices among the extras.
If the transposition loses an edge, its image is an earlier gain. -/
theorem Normal.support_prefix (h : Normal T mn G) (ha : m ≤ a.val) (hab : a < b)
    (hb : ∃ v, G.Adj b v) : ∃ v, G.Adj a v := by
  by_contra! iso
  let σ := Equiv.swap a b
  have sa : σ a = b := Equiv.swap_apply_left a b
  have sb : σ b = a := Equiv.swap_apply_right a b
  have no (x : Fin n) : ¬G.Adj x a := fun e ↦ iso x e.symm
  have lt : word (G.comap σ) < word G := by
    refine lt_of_le_of_ne (h.swap ha (by omega)) ?_
    intro eq
    obtain ⟨v, e⟩ := hb
    have e' : (G.comap σ).Adj b v := by rwa [word_injective eq]
    rw [SimpleGraph.comap_adj, sb] at e'
    exact iso _ e'
  obtain ⟨i, j, hij, e, lost, before⟩ := leading_edge lt
  have hia : i ≠ a := by rintro rfl; exact iso _ e
  have hja : j ≠ a := by rintro rfl; exact no _ e
  rw [SimpleGraph.comap_adj] at lost
  by_cases hib : i = b
  · subst i
    have sj : σ j = j := Equiv.swap_apply_of_ne_of_ne hja hij.ne'
    have gain : (G.comap σ).Adj a j := by rwa [SimpleGraph.comap_adj, sa, sj]
    have eq := before (toLex (a, j)) (Prod.Lex.lt_iff.mpr (.inl hab))
    exact iso _ ((agree_on_edge (hab.trans hij) eq).mp gain)
  have si : σ i = i := Equiv.swap_apply_of_ne_of_ne hia hib
  have hjb : j = b := by
    by_contra hne
    have sj : σ j = j := Equiv.swap_apply_of_ne_of_ne hja hne
    exact lost (by rwa [si, sj])
  subst j
  have gain : (G.comap σ).Adj i a := by rwa [SimpleGraph.comap_adj, si, sa]
  rcases hia.lt_or_gt with hia | hai
  · have eq := before (toLex (i, a)) (Prod.Lex.lt_iff.mpr (.inr ⟨rfl, hab⟩))
    exact no _ ((agree_on_edge hia eq).mp gain)
  · have eq := before (toLex (a, i)) (Prod.Lex.lt_iff.mpr (.inl hai))
    exact iso _ ((agree_on_edge hai eq).mp gain.symm)

end Erdos84
