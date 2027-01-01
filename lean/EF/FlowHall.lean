module
public import EF.FlowBase

/-! For a left subset S let I be its represented rows and J the columns
having no capacity units in S. Its neighbours include three disjoint
sets: the copies of its own capacity units, all units of I × J,
and all demand units outside J. -/
@[expose] public section
namespace EF.Flow
open Finset
open scoped Classical
universe u v
variable {ι : Type u} {κ : Type v} {a : ι → ℕ} {b : κ → ℕ} {r : ι → κ → ℕ}

def rows [DecidableEq ι] (S : Finset (Left a r)) := S.toLeft.image Sigma.fst
def cols [DecidableEq κ] (S : Finset (Left a r)) := S.toRight.image (fun e ↦ e.1.2)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] in
theorem apart (S : Finset (Left a r)) :
    Disjoint S.toRight (rectangle r (rows S) (cols S)ᶜ) := by
  refine disjoint_left.mpr fun e he mem ↦ ?_
  exact (mem_compl.mp (mem_rectangle.mp mem).2) (mem_image_of_mem _ he)

theorem cover (b : κ → ℕ) (S : Finset (Left a r)) :
    (S.toRight ∪ rectangle r (rows S) (cols S)ᶜ).disjSum (copies b (cols S)) ⊆
      S.biUnion (nbr b) := by
  rintro (e | y) mem
  · rcases mem_union.mp (inl_mem_disjSum.mp mem) with own | cell
    · exact mem_biUnion.mpr ⟨.inr e,mem_toRight.mp own,mem_nbr.mpr rfl⟩
    have row := (mem_rectangle.mp cell).1
    obtain ⟨x,hx,eq⟩ := mem_image.mp row
    exact mem_biUnion.mpr ⟨.inl x,mem_toLeft.mp hx,mem_nbr.mpr eq⟩
  have col := mem_copies.mp (inr_mem_disjSum.mp mem)
  obtain ⟨d,hd,eq⟩ := mem_image.mp col
  exact mem_biUnion.mpr ⟨.inr d,mem_toRight.mp hd,mem_nbr.mpr eq⟩

theorem hall (cut : ∀ I : Finset ι, ∀ J : Finset κ,
    ∑ i ∈ I, a i ≤ (∑ i ∈ I, ∑ j ∈ J, r i j) + ∑ j ∈ Jᶜ, b j)
    (S : Finset (Left a r)) : S.card ≤ (S.biUnion (nbr b)).card := by
  have row : S.toLeft.card ≤ ∑ i ∈ rows S, a i := within S.toLeft
  have bound := cut (rows S) (cols S)ᶜ
  rw [compl_compl] at bound
  refine le_trans ?_ (card_le_card (cover b S))
  rw [card_disjSum,card_union_of_disjoint (apart S),card_rectangle,card_copies]
  have count : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  omega

theorem matching (cut : ∀ I : Finset ι, ∀ J : Finset κ,
    ∑ i ∈ I, a i ≤ (∑ i ∈ I, ∑ j ∈ J, r i j) + ∑ j ∈ Jᶜ, b j) :
    ∃ m : Left a r → Right b r, Function.Injective m ∧ ∀ z, adjacency z (m z) := by
  obtain ⟨m,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp (hall cut)
  exact ⟨m,inj,fun z ↦ mem_nbr.mp (mem z)⟩

end EF.Flow
