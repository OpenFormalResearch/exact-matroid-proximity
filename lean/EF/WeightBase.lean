module
public import EF.Main

/-! Group sums and the two margins of a transportation matrix.
The identities hold in any additive commutative group of weights. -/
@[expose] public section
namespace EF.Weight
open Finset
universe u v w z
variable {α : Type u} {G : Type v} {ι : Type w} {κ : Type z}
  [Fintype ι] [Fintype κ]

theorem matrix [AddCommGroup G] (f : ι → κ → ℕ) (u : ι → G) (v : κ → G) :
    (∑ i, ∑ j, f i j • (u i - v j)) =
    (∑ i, (∑ j, f i j) • u i) - ∑ j, (∑ i, f i j) • v j := by
  simp only [nsmul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j ↦ f i j • v j)]
  simp only [sum_nsmul_assoc]

theorem partition [AddCommMonoid G] [DecidableEq α] {X : ι → Finset α} {C : Finset α}
    (p : Parts C X) (w : α → G) (u : ι → G) (same : ∀ i, ∀ e ∈ X i, w e = u i) :
    (∑ e ∈ C, w e) = ∑ i, (X i).card • u i := by
  have dis : ((univ : Finset ι) : Set ι).PairwiseDisjoint X :=
    fun i _ j _ ne ↦ p.separated i j ne
  rw [← p.cover,sum_biUnion dis]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_const]
  exact sum_congr rfl (same i)

theorem cancel [AddCommGroup G] [DecidableEq α] (w : α → G) (A B : Finset α) :
    (∑ e ∈ A \ B, w e) - ∑ e ∈ B \ A, w e =
      (∑ e ∈ A, w e) - ∑ e ∈ B, w e := by
  have part (C D : Finset α) :
      (∑ e ∈ C \ D, w e) + ∑ e ∈ C ∩ D, w e = ∑ e ∈ C, w e := by
    have sub : C ∩ D ⊆ C := inter_subset_left
    have eq : C \ (C ∩ D) = C \ D := by
      ext e
      by_cases h : e ∈ C <;> simp [h]
    rw [← eq]
    exact sum_sdiff sub
  rw [← part A B,← part B A,inter_comm B A,add_sub_add_right_eq_sub]

end EF.Weight
