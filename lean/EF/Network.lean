module
public import EF.Cut
public import EF.Flow

@[expose] public section

open Finset
namespace EF
universe u v w z
variable {α : Type u} [DecidableEq α] {Γ : Type v} [LinearOrder Γ]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
variable {A B : Finset α} {G : Finset α → Finset α → Finset α}
variable {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
variable {X : ι → Finset α} {Y : κ → Finset α}

/-- A cell stands for one genuine cost-nonincreasing exchange from B.
No disjointness between distinct cells is required. -/
structure Cell (𝓑 : Finset (Finset α)) (cost : Finset α → Γ)
    (B U V P Q : Finset α) (r : ℕ) : Prop where
  add_sub : P ⊆ U
  drop_sub : Q ⊆ V
  add_size : P.card = r
  drop_size : Q.card = r
  basis : (B \ Q) ∪ P ∈ 𝓑
  price : cost ((B \ Q) ∪ P) ≤ cost B

theorem reassemble (B C : Finset α) : (B \ (B \ C)) ∪ (C \ B) = C := by
  ext x
  by_cases h : x ∈ B <;> simp [h]

theorem cell_of_basis {U V C : Finset α} (hc : C ∈ 𝓑) (same : C.card = B.card)
    (allowed : C ⊆ B ∪ U) (forced : B \ V ⊆ C) (cc : cost C ≤ cost B) :
    Cell 𝓑 cost B U V (C \ B) (B \ C) (B \ C).card := by
  refine ⟨?_,?_,card_sdiff_comm same,rfl,?_,?_⟩
  · intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (allowed h)).resolve_left h'
  · intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    by_contra bad
    exact h' (forced (mem_sdiff.mpr ⟨h,bad⟩))
  · rwa [reassemble]
  · rwa [reassemble]

theorem Selector.cell (s : Selector 𝓑 cost A B G) (same : ∀ C ∈ 𝓑, C.card = B.card)
    (U V : Finset α) : Cell 𝓑 cost B U V (G U V \ B) (B \ G U V) (B \ G U V).card :=
  cell_of_basis (s.mem U V) (same _ (s.mem U V)) (s.allowed U V) (s.forced U V) (s.price U V)

/-- Integral transportation through the simultaneous selector capacities. -/
theorem Selector.route (s : Selector 𝓑 cost A B G) (same : ∀ C ∈ 𝓑, C.card = B.card)
    (px : Parts (A \ B) X) (py : Parts (B \ A) Y) :
    ∃ f : ι → κ → ℕ, (∀ i j, f i j ≤ (B \ G (X i) (Y j)).card) ∧
      (∀ i, ∑ j, f i j = (X i).card) ∧ ∀ j, ∑ i, f i j = (Y j).card := by
  classical
  have ha := s.mem A B
  rw [s.root] at ha
  apply transport _ _ _ _ (s.cut same px py)
  exact px.total.trans ((card_sdiff_comm (same _ ha)).trans py.total.symm)

/-- The two margins, actual exchanges, and capacity domination all refer to
one and the same integral matrix. -/
theorem Selector.network (s : Selector 𝓑 cost A B G) (same : ∀ C ∈ 𝓑, C.card = B.card)
    (px : Parts (A \ B) X) (py : Parts (B \ A) Y) :
    ∃ (P Q : ι → κ → Finset α) (r f : ι → κ → ℕ),
      (∀ i j, Cell 𝓑 cost B (X i) (Y j) (P i j) (Q i j) (r i j)) ∧
      (∀ i j, f i j ≤ r i j) ∧ (∀ i, ∑ j, f i j = (X i).card) ∧
      ∀ j, ∑ i, f i j = (Y j).card := by
  obtain ⟨f,hf,rows,cols⟩ := s.route same px py
  exact ⟨_,_,_,f,fun i j => s.cell same (X i) (Y j),hf,rows,cols⟩

end EF
