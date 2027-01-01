module
public import EF.Defs

/-! Restricted optima. Among original price minimizers, minimize the
number of points outside A, then a common additive tie-breaking weight.
No uniqueness of the minimizing set is required. -/
@[expose] public section
namespace EF.Selection
open Finset
open scoped Classical
universe u v
variable {α : Type u} [DecidableEq α] {Γ : Type v} [LinearOrder Γ]
  {𝓑 : Finset (Finset α)} {cost : Finset α → Γ} {A B C D U V : Finset α}
  {w : α → ℕ} {x y : α}

def penalty (A : Finset α) (x : α) : ℕ := if x ∈ A then 0 else 1

structure Admissible (𝓑 : Finset (Finset α)) (B U V C : Finset α) : Prop where
  mem : C ∈ 𝓑
  allowed : C ⊆ B ∪ U
  forced : B \ V ⊆ C

theorem baseline (hb : B ∈ 𝓑) (U V : Finset α) : Admissible 𝓑 B U V B :=
  ⟨hb,subset_union_left,sdiff_subset⟩

theorem Admissible.swap (h : Admissible 𝓑 B U V C)
    (free : x ∉ B \ V) (inside : y ∈ B ∪ U) (m : insert y (C.erase x) ∈ 𝓑) :
    Admissible 𝓑 B U V (insert y (C.erase x)) := by
  refine ⟨m,insert_subset inside ((erase_subset _ _).trans h.allowed),?_⟩
  intro z hz
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq ↦ free (eq ▸ hz),h.forced hz⟩)

structure Best (𝓑 : Finset (Finset α)) (cost : Finset α → Γ) (w : α → ℕ)
    (A B U V C : Finset α) : Prop where
  fit : Admissible 𝓑 B U V C
  cheap : ∀ D, Admissible 𝓑 B U V D → cost C ≤ cost D
  close : ∀ D, Admissible 𝓑 B U V D → cost D = cost C →
    ∑ x ∈ C, penalty A x ≤ ∑ x ∈ D, penalty A x
  light : ∀ D, Admissible 𝓑 B U V D → cost D = cost C →
    ∑ x ∈ D, penalty A x = ∑ x ∈ C, penalty A x → ∑ x ∈ C, w x ≤ ∑ x ∈ D, w x

theorem best (hb : B ∈ 𝓑) (cost : Finset α → Γ) (w : α → ℕ) (A U V : Finset α) :
    ∃ C, Best 𝓑 cost w A B U V C := by
  let S := 𝓑.filter (Admissible 𝓑 B U V)
  have base : B ∈ S := mem_filter.mpr ⟨hb,baseline hb U V⟩
  obtain ⟨X,hX,cheap⟩ := exists_min_image S cost ⟨B,base⟩
  let T := S.filter fun D ↦ cost D = cost X
  let p := fun D : Finset α ↦ ∑ x ∈ D, penalty A x
  obtain ⟨Y,hY,near⟩ := exists_min_image T p ⟨X,mem_filter.mpr ⟨hX,rfl⟩⟩
  let R := T.filter fun D ↦ p D = p Y
  obtain ⟨C,hC,light⟩ := exists_min_image R (fun D ↦ ∑ x ∈ D, w x)
    ⟨Y,mem_filter.mpr ⟨hY,rfl⟩⟩
  obtain ⟨ct,cp⟩ := mem_filter.mp hC
  obtain ⟨cs,cc⟩ := mem_filter.mp ct
  have ok (D) (hd : Admissible 𝓑 B U V D) : D ∈ S := mem_filter.mpr ⟨hd.mem,hd⟩
  have tie (D) (hd : Admissible 𝓑 B U V D) (eq : cost D = cost C) : D ∈ T :=
    mem_filter.mpr ⟨ok D hd,eq.trans cc⟩
  exact ⟨C,(mem_filter.mp cs).2,fun D hd ↦ cc.trans_le (cheap D (ok D hd)),
    fun D hd eq ↦ cp.trans_le (near D (tie D hd eq)),
    fun D hd eq e ↦ light D (mem_filter.mpr ⟨tie D hd eq,e.trans cp⟩)⟩

theorem Best.root (h : Best 𝓑 cost w A B A B C) (ha : A ∈ 𝓑)
    (opt : ∀ D ∈ 𝓑, cost A ≤ cost D) (same : ∀ D ∈ 𝓑, D.card = B.card) :
    C = A := by
  have a : Admissible 𝓑 B A B A := ⟨ha,subset_union_right,by simp⟩
  have price := le_antisymm (opt C h.fit.mem) (h.cheap A a)
  have near := h.close A a price
  have zero : ∑ x ∈ A, penalty A x = 0 := sum_eq_zero fun _ hx ↦ ite_eq_left hx
  rw [zero] at near
  refine eq_of_subset_of_card_le ?_ ((same A ha).trans (same C h.fit.mem).symm).le
  intro x hx
  by_contra out
  have eq := sum_erase_add C (penalty A) hx
  rw [show penalty A x = 1 from ite_eq_right out] at eq
  omega

end EF.Selection
