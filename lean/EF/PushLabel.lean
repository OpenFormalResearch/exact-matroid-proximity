module
public import EF.PushBase

/-! Merge one singleton label at a time into the destination labels.
The destination type is arbitrary and need not be finite. -/
@[expose] public section
namespace EF.Push
open Finset
universe u w
variable {α : Type u} {ι : Type w} [DecidableEq ι]

theorem relabel (f : α → ι) {a b : ι} (ne : a ≠ b) :
    counts (fun e ↦ if f e = a then b else f e) = fuse (counts f) a b := by
  funext C i
  simp only [counts,card_filter,fuse]
  by_cases ia : i = a
  · subst i
    rw [ite_eq_left rfl]
    refine sum_eq_zero fun e _ ↦ ?_
    by_cases h : f e = a
    · simp [h,ne.symm]
    simp [h]
  rw [ite_eq_right ia]
  by_cases ib : i = b
  · subst i
    rw [ite_eq_left rfl,← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases h : f e = a
    · simp [h,ne]
    simp [h]
  rw [ite_eq_right ib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases h : f e = a
  · simp [h,Ne.symm ia,Ne.symm ib]
  simp [h]

variable [DecidableEq α]

def tag (g : α → ι) (S : Finset α) (x : α) : α ⊕ ι :=
  if x ∈ S then .inr (g x) else .inl x

omit [DecidableEq ι] in
theorem tag_empty (g : α → ι) : tag g ∅ = raw ι := by
  funext x
  simp [tag,raw]

theorem tag_insert (g : α → ι) {x : α} {S : Finset α} (fresh : x ∉ S) :
    counts (tag g (insert x S)) = fuse (counts (tag g S)) (.inl x) (.inr (g x)) := by
  have eq : tag g (insert x S) =
      fun e ↦ if tag g S e = .inl x then .inr (g x) else tag g S e := by
    funext e
    by_cases ex : e = x
    · subst e
      simp [tag,fresh]
    by_cases es : e ∈ S <;> simp [tag,ex,es]
  rw [eq]
  exact relabel (tag g S) (by simp)

theorem small (g : α → ι) (S : Finset α) (x : α) (C : Finset α) :
    counts (tag g S) C (.inl x) ≤ 1 := by
  have sub : (C.filter fun e ↦ tag g S e = .inl x) ⊆ {x} := by
    intro e he
    have eq := (mem_filter.mp he).2
    by_cases m : e ∈ S
    · simp [tag,m] at eq
    simp [tag,m] at eq
    exact mem_singleton.mpr eq
  exact (card_le_card sub).trans_eq (card_singleton _)

end EF.Push
