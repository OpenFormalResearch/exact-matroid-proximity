module
public import EF.Rank
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset

namespace EF
universe u v w z
variable {α : Type u} [DecidableEq α]
variable {Γ : Type v} [LinearOrder Γ]
variable {ι : Type w} {κ : Type z} [Fintype ι]

/-- A partition indexed by any finite type. Empty parts are allowed. -/
structure Parts (T : Finset α) (X : ι → Finset α) : Prop where
  cover : univ.biUnion X = T
  separated : ∀ i i', i ≠ i' → Disjoint (X i) (X i')

namespace Parts
variable {T : Finset α} {X : ι → Finset α}

theorem block_subset (p : Parts T X) (i : ι) : X i ⊆ T := by
  rw [← p.cover]
  exact subset_biUnion_of_mem X (mem_univ i)

theorem group_subset (p : Parts T X) (I : Finset ι) : I.biUnion X ⊆ T :=
  biUnion_subset.mpr fun i _ => p.block_subset i

theorem mass (p : Parts T X) (I : Finset ι) :
    ∑ i ∈ I, (X i).card = (I.biUnion X).card := by
  exact (card_biUnion (fun i _ j _ h => p.separated i j h)).symm

theorem total (p : Parts T X) : ∑ i, (X i).card = T.card := by
  rw [p.mass, p.cover]

theorem outside [DecidableEq ι] (p : Parts T X) (I : Finset ι) :
    ∑ i ∈ Iᶜ, (X i).card = (T \ I.biUnion X).card := by
  have eq := sum_add_sum_compl I (fun i => (X i).card)
  rw [p.mass I, p.total] at eq
  have rev := card_sdiff_add_card_eq_card (p.group_subset I)
  omega
end Parts

namespace Selector
variable {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
variable {A B : Finset α} {G : Finset α → Finset α → Finset α}
variable {X : ι → Finset α} {Y : κ → Finset α}

/-- After restricting the allowed set and then tightening the mandatory set,
at most the number of newly forced elements outside A can be lost from U. -/
theorem lost (s : Selector 𝓑 cost A B G) (same : ∀ C ∈ 𝓑, C.card = B.card)
    {U V : Finset α} (ua : U ⊆ A) (vb : V ⊆ B) :
    U.card ≤ (U ∩ G U V).card + ((B \ A) \ V).card := by
  have kept := s.shrink ua B
  rw [s.root] at kept
  have old : U \ G U V ⊆ G U B \ G U V := by
    intro x hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨kept (mem_inter.mpr ⟨ua hu,mem_union.mpr (.inr hu)⟩),hn⟩
  have new : G U V \ G U B ⊆ (B \ A) \ V := by
    intro x hx
    obtain ⟨hxv,hxb⟩ := mem_sdiff.mp hx
    have forced := (mem_union.mp (s.force vb U hxv)).resolve_left hxb
    obtain ⟨hb,hnv⟩ := mem_sdiff.mp forced
    have hna : x ∉ A := fun ha => hxb (kept (mem_inter.mpr ⟨ha,mem_union.mpr (.inl hb)⟩))
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb,hna⟩,hnv⟩
  have eq := card_sdiff_comm ((same _ (s.mem U B)).trans (same _ (s.mem U V)).symm)
  have h := card_le_card old
  have h' := card_le_card new
  have part := card_sdiff_add_card_inter U (G U V)
  omega

/-- Tighten the mandatory set to a single free column. An absent element in
that column cannot reappear. -/
theorem missing (s : Selector 𝓑 cost A B G) (Z : Finset α) (J : Finset κ) :
    B \ G Z (J.biUnion Y) ⊆ J.biUnion (fun j => B \ G Z (Y j)) := by
  intro x hx
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hx
  have hxj : x ∈ J.biUnion Y := by
    by_contra h
    exact hn (s.forced Z _ (mem_sdiff.mpr ⟨hb,h⟩))
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hxj
  refine mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨hb,fun hg => ?_⟩⟩
  have h := s.force (subset_biUnion_of_mem Y hj) Z hg
  exact (mem_sdiff.mp ((mem_union.mp h).resolve_left hn)).2 hy

/-- Every selected element in one row survives when the other rows are
deleted. Each such element accounts for a missing B-element in some column. -/
theorem row (s : Selector 𝓑 cost A B G) (same : ∀ C ∈ 𝓑, C.card = B.card)
    (px : Parts (A \ B) X) (I : Finset ι) (J : Finset κ) (i : ι) (hi : i ∈ I) :
    (X i ∩ G (I.biUnion X) (J.biUnion Y)).card ≤
      ∑ j ∈ J, (B \ G (X i) (Y j)).card := by
  let V := J.biUnion Y
  have sub : X i ∩ G (I.biUnion X) V ⊆ G (X i) V \ B := by
    intro x hx
    obtain ⟨hxi,hxg⟩ := mem_inter.mp hx
    have h := s.shrink (subset_biUnion_of_mem X hi) V
    exact mem_sdiff.mpr ⟨h (mem_inter.mpr ⟨hxg,mem_union.mpr (.inr hxi)⟩),
      (mem_sdiff.mp (px.block_subset i hxi)).2⟩
  calc
    _ ≤ (G (X i) V \ B).card := card_le_card sub
    _ = (B \ G (X i) V).card := card_sdiff_comm (same _ (s.mem _ _))
    _ ≤ (J.biUnion fun j => B \ G (X i) (Y j)).card := card_le_card (s.missing _ J)
    _ ≤ _ := card_biUnion_le

/-- All cuts in the capacitated type network. Partitions are taken on the two
differences, so no disjointness of the original bases is needed. -/
theorem cut [Fintype κ] [DecidableEq κ] (s : Selector 𝓑 cost A B G)
    (same : ∀ C ∈ 𝓑, C.card = B.card)
    (px : Parts (A \ B) X) (py : Parts (B \ A) Y) (I : Finset ι) (J : Finset κ) :
    ∑ i ∈ I, (X i).card ≤ (∑ i ∈ I, ∑ j ∈ J, (B \ G (X i) (Y j)).card)
      + ∑ j ∈ Jᶜ, (Y j).card := by
  let U := I.biUnion X
  let V := J.biUnion Y
  have lower := s.lost same ((px.group_subset I).trans sdiff_subset)
    ((py.group_subset J).trans sdiff_subset)
  have sub : U ∩ G U V ⊆ I.biUnion (fun i => X i ∩ G U V) := by
    intro x hx
    obtain ⟨hu,hg⟩ := mem_inter.mp hx
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hxi,hg⟩⟩
  rw [px.mass, py.outside]
  apply lower.trans
  apply Nat.add_le_add_right
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (s.row same px I J)))

end Selector
end EF
