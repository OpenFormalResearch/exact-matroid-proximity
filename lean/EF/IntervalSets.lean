module
public import EF.Rank

/-! Elementary bookkeeping for replacing one element at either endpoint
of an interval of finite sets. -/
@[expose] public section
namespace EF.Interval
open Finset
universe u
variable {α : Type u} [DecidableEq α] {B C D : Finset α} {x y : α}

theorem fixed (hx : x ∈ C \ B) (y : α) : C ∩ B ⊆ insert y (C.erase x) ∩ B := by
  intro z hz
  obtain ⟨zc,zb⟩ := mem_inter.mp hz
  have ne : z ≠ x := by
    rintro rfl
    exact (mem_sdiff.mp hx).2 zb
  exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,zc⟩),zb⟩

theorem allowed (hy : y ∈ B \ C) (x : α) : insert y (C.erase x) ∪ B ⊆ C ∪ B := by
  intro z hz
  rcases mem_union.mp hz with left | right
  · rcases mem_insert.mp left with rfl | old
    · exact mem_union_right _ (mem_sdiff.mp hy).1
    exact mem_union_left _ (mem_erase.mp old).2
  exact mem_union_right _ right

theorem down (hx : x ∈ C \ B) (hy : y ∈ B \ C) :
    (insert y (C.erase x) \ B).card + 1 = (C \ B).card := by
  have eq : insert y (C.erase x) \ B = (C \ B).erase x := by
    ext z
    constructor
    · intro mem
      obtain ⟨in',out⟩ := mem_sdiff.mp mem
      rcases mem_insert.mp in' with rfl | old
      · exact (out (mem_sdiff.mp hy).1).elim
      obtain ⟨ne,zc⟩ := mem_erase.mp old
      exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨zc,out⟩⟩
    intro mem
    obtain ⟨ne,m⟩ := mem_erase.mp mem
    obtain ⟨zc,out⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,zc⟩),out⟩
  rw [eq,card_erase_add_one hx]

theorem up (hx : x ∈ D \ B) (hy : y ∉ D) :
    (D \ insert x (B.erase y)).card + 1 = (D \ B).card := by
  have eq : D \ insert x (B.erase y) = (D \ B).erase x := by
    ext z
    constructor
    · intro mem
      obtain ⟨zd,out⟩ := mem_sdiff.mp mem
      have zx : z ≠ x := fun e ↦ out (mem_insert.mpr (.inl e))
      have zy : z ≠ y := fun e ↦ hy (e ▸ zd)
      have zb : z ∉ B := fun h ↦ out (mem_insert_of_mem (mem_erase.mpr ⟨zy,h⟩))
      exact mem_erase.mpr ⟨zx,mem_sdiff.mpr ⟨zd,zb⟩⟩
    intro mem
    obtain ⟨ne,m⟩ := mem_erase.mp mem
    obtain ⟨zd,out⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨zd,fun h ↦ out (mem_erase.mp ((mem_insert.mp h).resolve_left ne)).2⟩
  rw [eq,card_erase_add_one hx]

theorem advance (hx : x ∈ C \ B) (hy : y ∈ B \ C)
    (lo : insert x (B.erase y) ∩ C ⊆ D) (hi : D ⊆ insert x (B.erase y) ∪ C) :
    (D \ insert x (B.erase y)).card + 1 = (D \ B).card := by
  have xd := lo (mem_inter.mpr ⟨mem_insert_self _ _,(mem_sdiff.mp hx).1⟩)
  have yx : y ≠ x := fun e ↦ (mem_sdiff.mp hx).2 (e ▸ (mem_sdiff.mp hy).1)
  have yd : y ∉ D := by
    intro mem
    obtain h := (mem_union.mp (hi mem)).resolve_right (mem_sdiff.mp hy).2
    exact (mem_erase.mp ((mem_insert.mp h).resolve_left yx)).1 rfl
  exact up (mem_sdiff.mpr ⟨xd,(mem_sdiff.mp hx).2⟩) yd

end EF.Interval
