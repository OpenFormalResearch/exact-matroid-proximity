module
public import EF.WalkConvex

@[expose] public section
noncomputable section
namespace EF.LP
open Finset Walk
universe u v
variable {α : Type u} [DecidableEq α] [Fintype α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {w : α → δ → ℤ} {s : δ → ℤ} {A B : Finset α}

omit [Fintype α] in
theorem Walk.two (val : Valued 𝓑 c) (ha : A ∈ 𝓑) (hb : B ∈ 𝓑) (ne : A ≠ B) :
    2 ≤ len A B := by
  have a : ¬A ⊆ B := fun h => ne (eq_of_subset_of_card_le h (val.card_eq hb ha).le)
  have b : ¬B ⊆ A := fun h => ne.symm (eq_of_subset_of_card_le h (val.card_eq ha hb).le)
  have h := card_pos.mpr (sdiff_nonempty.mpr a)
  have k := card_pos.mpr (sdiff_nonempty.mpr b)
  have m : 2 ≤ steps A B := by unfold steps; omega
  unfold len
  exact_mod_cast m

/-- Conformal convex paths on exact binary fibres. Costs need not be
optimal at either endpoint. Every step is short and every subpath lies
below its cost chord, with distance measured in indicator L¹. -/
theorem conformal_path (val : Valued 𝓑 c) (D : ℕ)
    (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (ea : ∀ a, (∑ e ∈ A, w e a) = s a) (eb : ∀ a, (∑ e ∈ B, w e a) = s a) :
    ∃ n : ℕ, ∃ p : ℕ → Finset α, p 0 = A ∧ p n = B ∧
      (∀ i ≤ n, p i ∈ 𝓑 ∧ ∀ a, (∑ e ∈ p i, w e a) = s a) ∧
      (∀ i j k, i ≤ j → j ≤ k → k ≤ n → p i ∩ p k ⊆ p j ∧ p j ⊆ p i ∪ p k) ∧
      (∀ i < n, 2 ≤ len (p i) (p (i+1)) ∧ len (p i) (p (i+1)) ≤ bound 𝓑 w D) ∧
      (∑ i ∈ range n, len (p i) (p (i+1))) = (∑ e, |inc A e - inc B e|) ∧
      (∀ i j, i ≤ j → j < n → slope c (p i) (p (i+1)) ≤ slope c (p j) (p (j+1))) ∧
      (∀ i j k, i ≤ j → j ≤ k → k ≤ n →
        len (p i) (p k) * c (p j) ≤
          len (p j) (p k) * c (p i) + len (p i) (p j) * c (p k)) ∧
      (∀ a, c A ≤ a → c B ≤ a → ∀ i ≤ n, c (p i) ≤ a) ∧
      ((∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c B ≤ c C) →
        ∀ i j, i ≤ j → j ≤ n → c (p j) ≤ c (p i)) := by
  obtain ⟨n,p,t⟩ := Walk.trace val D diam ha hb ea eb
  refine ⟨n,p,t.start,t.finish,t.legal,fun _ _ _ => t.nested,?_,?_,
    fun _ _ => t.monotone,fun _ _ _ => t.chord,fun _ => t.sublevel,
    fun best _ _ => t.decreasing best⟩
  · intro i hi
    have h := t.first i hi
    exact ⟨Walk.two val (t.legal i hi.le).1 h.member h.move,t.small i hi⟩
  rw [t.length le_rfl,t.finish,formula]

end EF.LP
end
