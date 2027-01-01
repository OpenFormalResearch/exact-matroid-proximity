module
public import EF.FlowRoute

/-! Count the routed row units with each pair of labels.
Injection into the labelled capacity units gives every cell bound.
Bijection onto the demand units gives every column sum. -/
@[expose] public section
namespace EF.Flow
open Finset
open scoped Classical
universe u v
variable {ι : Type u} {κ : Type v} {a : ι → ℕ} {b : κ → ℕ} {r : ι → κ → ℕ}
  {e : Copy a → Arc r} {y : Copy a → Copy b}

theorem card_single (a : ι → ℕ) (i : ι) : (copies a {i}).card = a i := by
  rw [card_copies,sum_singleton]

variable [DecidableEq κ]

def cell (y : Copy a → Copy b) (i : ι) (j : κ) :=
  (copies a {i}).filter fun x ↦ (y x).1 = j

theorem mem_cell {i : ι} {j : κ} {x : Copy a} :
    x ∈ cell y i j ↔ x.1 = i ∧ (y x).1 = j := by
  rw [cell,mem_filter,mem_copies,mem_singleton]

theorem capacity (ei : Function.Injective e) (row : ∀ x, x.1 = (e x).1.1)
    (col : ∀ x, (e x).1.2 = (y x).1) (i : ι) (j : κ) : (cell y i j).card ≤ r i j := by
  have sub : (cell y i j).image e ⊆ rectangle r {i} {j} := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨hi,hj⟩ := mem_cell.mp hx
    exact mem_rectangle.mpr ⟨mem_singleton.mpr ((row x).symm.trans hi),
      mem_singleton.mpr ((col x).trans hj)⟩
  have le := card_le_card sub
  rwa [card_image_of_injective _ ei,card_rectangle,sum_singleton,sum_singleton] at le

theorem rows_exact [Fintype κ] (y : Copy a → Copy b) (i : ι) :
    ∑ j, (cell y i j).card = a i := by
  have eq := sum_card_fiberwise_eq_card_filter (copies a {i}) univ (fun x ↦ (y x).1)
  rw [filter_eq_self.mpr (fun _ _ ↦ mem_univ _),card_single] at eq
  exact eq

theorem cols_exact [Fintype ι] [DecidableEq ι] (bij : Function.Bijective y) (j : κ) :
    ∑ i, (cell y i j).card = b j := by
  let S := univ.filter fun x : Copy a ↦ (y x).1 = j
  have part (i : ι) : cell y i j = S.filter fun x ↦ x.1 = i := by
    ext x
    simp [mem_cell,S,and_comm]
  have cover : S.image y = copies b {j} := by
    ext z
    rw [mem_copies,mem_singleton]
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2
    intro hz
    obtain ⟨x,rfl⟩ := bij.2 z
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  have eq := sum_card_fiberwise_eq_card_filter S univ Sigma.fst
  rw [filter_eq_self.mpr (fun _ _ ↦ mem_univ _),← card_image_of_injective S bij.1,
    cover,card_single] at eq
  simp only [part]
  exact eq

end EF.Flow
