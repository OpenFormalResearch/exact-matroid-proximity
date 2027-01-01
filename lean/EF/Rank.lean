module
public import EF.Defs

@[expose] public section
open Finset

namespace EF
universe u v
variable {α : Type u} [DecidableEq α]
variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}

/-- Symmetric valuated exchange already implies equal cardinalities. -/
theorem Valued.card_eq (val : Valued 𝓑 cost) {C D : Finset α} (hc : C ∈ 𝓑) (hd : D ∈ 𝓑) :
    C.card = D.card := by
  by_cases sub : C ⊆ D
  · have rev : D ⊆ C := by
      by_contra h
      obtain ⟨x,hx⟩ := sdiff_nonempty.mpr h
      obtain ⟨y,hy,_⟩ := val D hd C hc x hx
      exact (mem_sdiff.mp hy).2 (sub (mem_sdiff.mp hy).1)
    rw [Subset.antisymm sub rev]
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr sub
  obtain ⟨y,hy,hc',_⟩ := val C hc D hd x hx
  have dec : (insert y (C.erase x) \ D).card < (C \ D).card := by
    apply card_lt_card
    constructor
    · intro z hz
      obtain ⟨hz',hne⟩ := mem_sdiff.mp hz
      rcases mem_insert.mp hz' with rfl | hz'
      · exact (hne (mem_sdiff.mp hy).1).elim
      exact mem_sdiff.mpr ⟨(mem_erase.mp hz').2,hne⟩
    · intro bad
      have hxy : x ≠ y := fun h => (mem_sdiff.mp hx).2 (h ▸ (mem_sdiff.mp hy).1)
      simpa [hxy] using (mem_sdiff.mp (bad hx)).1
  have ce : (insert y (C.erase x)).card = C.card := by
    rw [card_insert_of_notMem, card_erase_add_one (mem_sdiff.mp hx).1]
    exact fun h => (mem_sdiff.mp hy).2 (mem_erase.mp h).2
  exact ce.symm.trans (Valued.card_eq val hc' hd)
termination_by (C \ D).card

end EF
