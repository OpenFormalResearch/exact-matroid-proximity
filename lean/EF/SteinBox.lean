module
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

/-!
# From bounded prefixes to a short zero sum

Vectors are indexed by labels, so equal vectors retain their multiplicity.
A prefix family is a nested sequence of subsets, with one set of every
size. No assumption on the ambient label type is necessary.
-/
@[expose] public section
namespace EF.Stein
open Finset
open scoped Classical
universe u v
variable {β : Type u} {δ : Type v} [Fintype δ]

/-- Prefixes of a rearrangement, in set form. The values after the last
index may be taken to be the whole set. -/
structure Prefixes (s : Finset β) (P : ℕ → Finset β) : Prop where
  sub : ∀ k, P k ⊆ s
  card : ∀ k ≤ s.card, (P k).card = k
  mono : ∀ i j, i ≤ j → P i ⊆ P j

/-- Encode an integer from the symmetric interval [-R,R]. -/
def encode (R : ℕ) (z : ℤ) (hz : |z| ≤ (R:ℤ)) : Fin (2*R+1) :=
  ⟨(z + R).toNat,by
    have hh := abs_le.mp hz
    omega⟩

theorem encode_inj {R : ℕ} {x y : ℤ} {hx : |x| ≤ (R:ℤ)} {hy : |y| ≤ (R:ℤ)}
    (e : encode R x hx = encode R y hy) : x = y := by
  have q : (x+R).toNat = (y+R).toNat := congrArg Fin.val e
  have a := abs_le.mp hx
  have b := abs_le.mp hy
  omega

/-- If the sequence is too long, use only the initial box-size plus one
prefixes. The difference of two equally labelled prefixes is short. -/
theorem short_of_prefixes {s : Finset β} {P : ℕ → Finset β}
    (v : β → δ → ℤ) (R : ℕ) (h : Prefixes s P)
    (bd : ∀ k a, |∑ x ∈ P k, v x a| ≤ (R:ℤ))
    (ne : s.Nonempty) (zero : ∀ a, ∑ x ∈ s, v x a = 0) :
    ∃ B ⊆ s, B.Nonempty ∧ (∀ a, ∑ x ∈ B, v x a = 0) ∧
      B.card ≤ (2*R+1)^Fintype.card δ := by
  let L := (2*R+1)^Fintype.card δ
  by_cases small : s.card ≤ L
  · exact ⟨s,Subset.rfl,ne,zero,small⟩
  let f : Fin (L+1) → δ → Fin (2*R+1) := fun i a ↦ encode R _ (bd i a)
  have ex : Fintype.card (δ → Fin (2*R+1)) < Fintype.card (Fin (L+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self L
  obtain ⟨i,j,ij,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f ex
  have ordered : ∃ i j : Fin (L+1), i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne ij with lt | gt
    · exact ⟨i,j,lt,same⟩
    exact ⟨j,i,gt,same.symm⟩
  obtain ⟨i,j,lt,eq⟩ := ordered
  have inc := h.mono i j (Fin.le_iff_val_le_val.mp lt.le)
  have ci := h.card i (by omega)
  have cj := h.card j (by omega)
  have count : (P j \ P i).card = j.val - i.val := by
    rw [card_sdiff_of_subset inc,ci,cj]
  refine ⟨P j \ P i,sdiff_subset.trans (h.sub j),card_pos.mp (by omega),?_,?_⟩
  · intro a
    rw [sum_sdiff_eq_sub inc]
    exact sub_eq_zero.mpr (encode_inj (congrFun eq a)).symm
  change (P j \ P i).card ≤ L
  omega

end EF.Stein
end
