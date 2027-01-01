module
public import EF.Select
public import EF.Tight

@[expose] public section

open Finset
namespace EF
universe u v w z
variable {α : Type u} [DecidableEq α]
variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
variable {A B : Finset α}
variable {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
variable {X : ι → Finset α} {Y : κ → Finset α}

/-- The capacitated valuation theorem. The family can lie in an infinite
ambient type. Neither rank, disjoint bases, nor a max-flow theorem are inputs. -/
theorem Valued.network (val : Valued 𝓑 cost) (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (opt : ∀ C ∈ 𝓑, cost A ≤ cost C) (px : Parts (A \ B) X) (py : Parts (B \ A) Y) :
    ∃ (P Q : ι → κ → Finset α) (r f : ι → κ → ℕ),
      (∀ i j, Cell 𝓑 cost B (X i) (Y j) (P i j) (Q i j) (r i j)) ∧
      (∀ i j, f i j ≤ r i j) ∧ (∀ i, ∑ j, f i j = (X i).card) ∧
      ∀ j, ∑ i, f i j = (Y j).card := by
  have same : ∀ C ∈ 𝓑, C.card = B.card := fun _ hc => val.card_eq hc hb
  obtain ⟨G,s⟩ := select val ha hb opt same
  exact s.network same px py

/-- Exact amounts are realizable cell by cell. Both margins are saturated. -/
theorem Valued.exactFlow (val : Valued 𝓑 cost) (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (opt : ∀ C ∈ 𝓑, cost A ≤ cost C) (px : Parts (A \ B) X) (py : Parts (B \ A) Y) :
    ∃ (P Q : ι → κ → Finset α) (f : ι → κ → ℕ),
      (∀ i j, Cell 𝓑 cost B (X i) (Y j) (P i j) (Q i j) (f i j)) ∧
      (∀ i, ∑ j, f i j = (X i).card) ∧ ∀ j, ∑ i, f i j = (Y j).card := by
  obtain ⟨S,T,r,f,cells,cap,rows,cols⟩ := val.network ha hb opt px py
  obtain ⟨P,Q,c⟩ := realize val hb px cells cap
  exact ⟨P,Q,f,c,rows,cols⟩

/-- Full expanded statement from the symmetric inequality to the exchanges
and transportation matrix. Each exchange is measured from the same base B. -/
theorem exchangeFlow
    (ex : ∀ C ∈ 𝓑, ∀ D ∈ 𝓑, ∀ x ∈ C \ D,
      ∃ y ∈ D \ C, insert y (C.erase x) ∈ 𝓑 ∧ insert x (D.erase y) ∈ 𝓑 ∧
        cost (insert y (C.erase x)) + cost (insert x (D.erase y)) ≤ cost C + cost D)
    (ha : A ∈ 𝓑) (hb : B ∈ 𝓑) (opt : ∀ C ∈ 𝓑, cost A ≤ cost C)
    (coverX : univ.biUnion X = A \ B) (sepX : ∀ i i', i ≠ i' → Disjoint (X i) (X i'))
    (coverY : univ.biUnion Y = B \ A) (sepY : ∀ j j', j ≠ j' → Disjoint (Y j) (Y j')) :
    ∃ (P Q : ι → κ → Finset α) (f : ι → κ → ℕ),
      (∀ i j, P i j ⊆ X i ∧ Q i j ⊆ Y j ∧ (P i j).card = f i j ∧
        (Q i j).card = f i j ∧ (B \ Q i j) ∪ P i j ∈ 𝓑 ∧
        cost ((B \ Q i j) ∪ P i j) ≤ cost B) ∧
      (∀ i, ∑ j, f i j = (X i).card) ∧ ∀ j, ∑ i, f i j = (Y j).card := by
  obtain ⟨P,Q,f,cells,rows,cols⟩ := Valued.exactFlow (show Valued 𝓑 cost from ex)
    ha hb opt ⟨coverX,sepX⟩ ⟨coverY,sepY⟩
  refine ⟨P,Q,f,fun i j => ?_,rows,cols⟩
  have h := cells i j
  exact ⟨h.add_sub,h.drop_sub,h.add_size,h.drop_size,h.basis,h.price⟩

end EF
