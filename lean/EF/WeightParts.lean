module
public import EF.WeightBase

/-! Reuse the original partitions on the two new differences. No
assumption of disjointness between the original bases is needed. -/
@[expose] public section
namespace EF.Weight
open Finset
universe u w z
variable {α : Type u} [DecidableEq α] {ι : Type w} {κ : Type z}
  [Fintype ι] [Fintype κ] {X : ι → Finset α} {Y : κ → Finset α}
  {A B D : Finset α}

theorem add_sub (hi : D ⊆ A ∪ B) : D \ B ⊆ A \ B := by
  intro e he
  obtain ⟨hd,out⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨(mem_union.mp (hi hd)).resolve_right out,out⟩

theorem drop_sub (lo : A ∩ B ⊆ D) : B \ D ⊆ B \ A := by
  intro e he
  obtain ⟨hb,out⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨hb,fun ha ↦ out (lo (mem_inter.mpr ⟨ha,hb⟩))⟩

theorem added (px : Parts (A \ B) X) (hi : D ⊆ A ∪ B) :
    Parts (D \ B) (fun i ↦ D ∩ X i) := by
  refine ⟨?_,fun i j ne ↦ (px.separated i j ne).mono inter_subset_right inter_subset_right⟩
  ext e
  constructor
  · intro he
    obtain ⟨i,_,h⟩ := mem_biUnion.mp he
    obtain ⟨hd,hx⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨hd,(mem_sdiff.mp (px.block_subset i hx)).2⟩
  intro he
  obtain ⟨i,hi',hx⟩ := mem_biUnion.mp (px.cover.symm.subset (add_sub hi he))
  exact mem_biUnion.mpr ⟨i,hi',mem_inter.mpr ⟨(mem_sdiff.mp he).1,hx⟩⟩

theorem dropped (py : Parts (B \ A) Y) (lo : A ∩ B ⊆ D) :
    Parts (B \ D) (fun j ↦ Y j \ D) := by
  refine ⟨?_,fun i j ne ↦ (py.separated i j ne).mono sdiff_subset sdiff_subset⟩
  ext e
  constructor
  · intro he
    obtain ⟨j,_,h⟩ := mem_biUnion.mp he
    obtain ⟨hy,out⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (py.block_subset j hy)).1,out⟩
  intro he
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp (py.cover.symm.subset (drop_sub lo he))
  exact mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨hy,(mem_sdiff.mp he).2⟩⟩

theorem distance (lo : A ∩ B ⊆ D) (hi : D ⊆ A ∪ B) :
    (A \ D).card + (D \ B).card = (A \ B).card := by
  have eq : (A \ B) \ (D \ B) = A \ D := by
    ext e
    constructor
    · intro he
      obtain ⟨ab,out⟩ := mem_sdiff.mp he
      obtain ⟨ha,nb⟩ := mem_sdiff.mp ab
      exact mem_sdiff.mpr ⟨ha,fun hd ↦ out (mem_sdiff.mpr ⟨hd,nb⟩)⟩
    intro he
    obtain ⟨ha,out⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,fun hb ↦ out (lo (mem_inter.mpr ⟨ha,hb⟩))⟩,
      fun h ↦ out (mem_sdiff.mp h).1⟩
  rw [← eq]
  exact card_sdiff_add_card_eq_card (add_sub hi)

theorem progress (px : Parts (A \ B) X) {l : ι → κ → ℕ}
    (lo : A ∩ B ⊆ D) (hi : D ⊆ A ∪ B)
    (rowD : ∀ i, (D ∩ X i).card = ∑ j, l i j) :
    (A \ D).card + (∑ i, ∑ j, l i j) = (A \ B).card := by
  have sum : (∑ i, ∑ j, l i j) = (D \ B).card := by
    rw [← (added px hi).total]
    exact sum_congr rfl fun i _ ↦ (rowD i).symm
  rw [sum,distance lo hi]

end EF.Weight
