module
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
open Finset

namespace EF
universe u v
variable {α : Type u} [DecidableEq α]
variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Symmetric valuated exchange for a finite family. No rank condition is assumed. -/
def Valued (𝓑 : Finset (Finset α)) (cost : Finset α → Γ) : Prop :=
  ∀ C ∈ 𝓑, ∀ D ∈ 𝓑, ∀ x ∈ C \ D,
  ∃ y ∈ D \ C, insert y (C.erase x) ∈ 𝓑 ∧ insert x (D.erase y) ∈ 𝓑 ∧
    cost (insert y (C.erase x)) + cost (insert x (D.erase y)) ≤ cost C + cost D

/-- A simultaneous choice of restricted bases. U is allowed and V may be removed. -/
structure Selector (𝓑 : Finset (Finset α)) (cost : Finset α → Γ)
    (A B : Finset α) (G : Finset α → Finset α → Finset α) : Prop where
  mem : ∀ U V, G U V ∈ 𝓑
  allowed : ∀ U V, G U V ⊆ B ∪ U
  forced : ∀ U V, B \ V ⊆ G U V
  price : ∀ U V, cost (G U V) ≤ cost B
  root : G A B = A
  shrink : ∀ {U' U : Finset α}, U' ⊆ U → ∀ V, G U V ∩ (B ∪ U') ⊆ G U' V
  force : ∀ {V' V : Finset α}, V' ⊆ V → ∀ U, G U V' ⊆ G U V ∪ (B \ V')

end EF
