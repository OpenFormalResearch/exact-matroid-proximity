module
public import EF.Network
public import EF.Interval

@[expose] public section

open Finset
namespace EF
universe u v w z
variable {α : Type u} [DecidableEq α]
variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
variable {A B P Q U V : Finset α} {r d : ℕ}
variable {ι : Type w} {κ : Type z} [Fintype ι]
variable {X : ι → Finset α} {Y : κ → Finset α}

/-- A cell can be reduced to any smaller integral capacity without increasing
the price above that of B. The new sets lie inside the original witnesses. -/
theorem Cell.trim (h : Cell 𝓑 cost B U V P Q r) (val : Valued 𝓑 cost)
    (hb : B ∈ 𝓑) (apart : Disjoint U B) (hd : d ≤ r) :
    ∃ P' Q', Cell 𝓑 cost B P Q P' Q' d := by
  let C := (B \ Q) ∪ P
  have pc : C \ B = P := by
    ext x
    constructor
    · intro hx
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
      exact (mem_union.mp hu).resolve_left (fun hq => hn (mem_sdiff.mp hq).1)
    · intro hp
      exact mem_sdiff.mpr ⟨mem_union.mpr (.inr hp),disjoint_left.mp apart (h.add_sub hp)⟩
  have le : d ≤ (C \ B).card := by rwa [pc,h.add_size]
  obtain ⟨D,hD,lo,hi,size,cheap⟩ := val.interpolate hb h.basis le_rfl h.price le
  have allowed : D ⊆ B ∪ P := by
    exact hi.trans (union_subset subset_union_left
      (union_subset (sdiff_subset.trans subset_union_left) subset_union_right))
  have forced : B \ Q ⊆ D := by
    intro x hx
    exact lo (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,mem_union.mpr (.inl hx)⟩)
  have same := val.card_eq hD hb
  have q := cell_of_basis hD same allowed forced cheap
  rw [← card_sdiff_comm same,size] at q
  exact ⟨_,_,q⟩

/-- In particular each cell can realize the *actual* routed amount.
This is a separate exchange for each pair of parts. -/
theorem realize (val : Valued 𝓑 cost) (hb : B ∈ 𝓑) (px : Parts (A \ B) X)
    {S T : ι → κ → Finset α} {R f : ι → κ → ℕ}
    (cells : ∀ i j, Cell 𝓑 cost B (X i) (Y j) (S i j) (T i j) (R i j))
    (le : ∀ i j, f i j ≤ R i j) :
    ∃ P Q : ι → κ → Finset α, ∀ i j, Cell 𝓑 cost B (X i) (Y j) (P i j) (Q i j) (f i j) := by
  have localCell (i : ι) (j : κ) : ∃ p q, Cell 𝓑 cost B (X i) (Y j) p q (f i j) := by
    have apart : Disjoint (X i) B := disjoint_left.mpr fun _ hx =>
      (mem_sdiff.mp (px.block_subset i hx)).2
    obtain ⟨p,q,c⟩ := (cells i j).trim val hb apart (le i j)
    exact ⟨p,q,c.add_sub.trans (cells i j).add_sub,c.drop_sub.trans (cells i j).drop_sub,
      c.add_size,c.drop_size,c.basis,c.price⟩
  choose P Q chosen using localCell
  exact ⟨P,Q,chosen⟩

end EF
