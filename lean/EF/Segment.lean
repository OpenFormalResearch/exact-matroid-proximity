module
public import EF.Core

@[expose] public section
open Finset
open scoped Classical
namespace EF
universe u v w z
variable {α : Type u} [DecidableEq α]
variable {A B C D : Finset α} {x y : α}
variable {𝓑 : Finset (Finset α)} {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
variable {cost : Finset α → Γ}

/-- Keep every common element and exclude all elements outside the two bases. -/
structure Between (A B C : Finset α) : Prop where
  lo : A ∩ B ⊆ C
  hi : C ⊆ A ∪ B

theorem Between.right (A B : Finset α) : Between A B B :=
  ⟨inter_subset_right,subset_union_right⟩

theorem Between.left (A B : Finset α) : Between A B A :=
  ⟨inter_subset_left,subset_union_left⟩

theorem Between.swap (u : Between A B C) (v : Between A B D)
    (hx : x ∈ C \ D) (hy : y ∈ D \ C) :
    Between A B (insert y (C.erase x)) := by
  refine ⟨?_,insert_subset (v.hi (mem_sdiff.mp hy).1) ((erase_subset _ _).trans u.hi)⟩
  intro z hz
  have ne : z ≠ x := fun eq => (mem_sdiff.mp hx).2 (eq ▸ v.lo hz)
  exact mem_insert_of_mem (mem_erase.mpr ⟨ne,u.lo hz⟩)

noncomputable def window (𝓑 : Finset (Finset α)) (A B : Finset α) :=
  𝓑.filter (Between A B)

theorem Valued.window (val : Valued 𝓑 cost) (A B : Finset α) :
    Valued (EF.window 𝓑 A B) cost := by
  intro C hc D hd x hx
  obtain ⟨cm,bc⟩ := mem_filter.mp hc
  obtain ⟨dm,bd⟩ := mem_filter.mp hd
  obtain ⟨y,hy,hg,hh,p⟩ := val C cm D dm x hx
  exact ⟨y,hy,mem_filter.mpr ⟨hg,bc.swap bd hx hy⟩,mem_filter.mpr ⟨hh,bd.swap bc hy hx⟩,p⟩

variable {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
variable {X : ι → Finset α} {Y : κ → Finset α}

namespace Mix

def groups (X : ι → Finset α) (Y : κ → Finset α) := Sum.elim X Y

theorem apart (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (i : ι) (j : κ) : Disjoint (X i) (Y j) := by
  exact disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp (px.block_subset i h)).2 (mem_sdiff.mp (py.block_subset j k)).1

theorem distinct (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (i j : ι ⊕ κ) (ne : i ≠ j) : Disjoint (groups X Y i) (groups X Y j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact px.separated i j fun eq => ne (congrArg Sum.inl eq)
    | inr j => exact apart px py i j
  | inr i =>
    cases j with
    | inl j => exact (apart px py j i).symm
    | inr j => exact py.separated i j fun eq => ne (congrArg Sum.inr eq)

noncomputable def label (X : ι → Finset α) (Y : κ → Finset α) (e : α) : Option (ι ⊕ κ) :=
  if h : ∃ i, e ∈ groups X Y i then some h.choose else none

theorem labeled (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (e : α) (i : ι ⊕ κ) : label X Y e = some i ↔ e ∈ groups X Y i := by
  unfold label
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · intro eq
      rw [← eq]
      exact h.choose_spec
    · intro hi
      by_contra ne
      exact disjoint_left.mp (distinct px py h.choose i ne) h.choose_spec hi
  next h =>
    exact ⟨fun bad => (by contradiction),fun hi => (h ⟨i,hi⟩).elim⟩

theorem fibers (px : Parts (A \ B) X) (py : Parts (B \ A) Y) (C : Finset α) (i : ι ⊕ κ) :
    (C.filter fun e => label X Y e = some i) = C ∩ groups X Y i := by
  ext e
  rw [mem_filter,mem_inter,labeled px py]

theorem shared (px : Parts (A \ B) X) (py : Parts (B \ A) Y) (between : Between A B C) :
    (C.filter fun e => label X Y e = none) = A ∩ B := by
  ext e
  rw [mem_filter,mem_inter]
  constructor
  · rintro ⟨m,empty⟩
    have ha : e ∉ A \ B := by
      intro h
      rw [← px.cover] at h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      have eq := (labeled px py e (.inl i)).mpr hi
      rw [empty] at eq
      contradiction
    have hb : e ∉ B \ A := by
      intro h
      rw [← py.cover] at h
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      have eq := (labeled px py e (.inr j)).mpr hj
      rw [empty] at eq
      contradiction
    rcases mem_union.mp (between.hi m) with h|h
    · exact ⟨h,by_contra fun n => ha (mem_sdiff.mpr ⟨h,n⟩)⟩
    exact ⟨by_contra fun n => hb (mem_sdiff.mpr ⟨h,n⟩),h⟩
  rintro ⟨ha,hb⟩
  refine ⟨between.lo (mem_inter.mpr ⟨ha,hb⟩),?_⟩
  cases he : label X Y e with
  | none => rfl
  | some i =>
    have h := (labeled px py e i).mp he
    cases i with
    | inl i => exact ((mem_sdiff.mp (px.block_subset i h)).2 hb).elim
    | inr j => exact ((mem_sdiff.mp (py.block_subset j h)).2 ha).elim

end Mix
end EF
