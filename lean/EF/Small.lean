module
public import EF.SmallApply
public import EF.Stein

/-!
# Small zero-sum blocks in an integer transportation matrix
The selected flow amounts stay below the original ones, sum to a positive
integer, cancel every vector coordinate, and fit the unit mixture budget.
-/
@[expose] public section
namespace EF
open Finset
universe u v w
variable {ι : Type u} {κ : Type v} {δ : Type w} [Fintype ι] [Fintype κ] [Fintype δ]

/-- The occupied-cell threshold also bounds the selected length and gives
a strictly positive unused part of the mixture budget. -/
theorem smallBlockActive (f : ι → κ → ℕ) (w : ι → κ → δ → ℤ) (D d : ℕ)
    (bd : ∀ i j a, |w i j a| ≤ (D : ℤ))
    (diff : ∀ a, |∑ i, ∑ j, (f i j : ℤ) * w i j a| ≤ (d : ℤ) * D)
    (big : (2 * Fintype.card δ * D + 1) ^ Fintype.card δ * (Small.active f + d) <
      (∑ i, ∑ j, f i j) + d) :
    ∃ l : ι → κ → ℕ, (∀ i j, l i j ≤ f i j) ∧ 0 < (∑ i, ∑ j, l i j) ∧
      (∑ i, ∑ j, l i j) ≤ (2 * Fintype.card δ * D + 1) ^ Fintype.card δ ∧
      (∀ a, ∑ i, ∑ j, (l i j : ℤ) * w i j a = 0) ∧
      (∑ i, ∑ j, (l i j : ℝ) / (f i j : ℝ)) < 1 :=
  Small.fromShort f w D d _ (fun v ↦ shortZero v D) bd diff big

/-- A sufficient threshold using only the numbers of rows and columns.
Empty cells contribute zero to the final charge. -/
theorem smallBlock (f : ι → κ → ℕ) (w : ι → κ → δ → ℤ) (D d : ℕ)
    (bd : ∀ i j a, |w i j a| ≤ (D : ℤ))
    (diff : ∀ a, |∑ i, ∑ j, (f i j : ℤ) * w i j a| ≤ (d : ℤ) * D)
    (big : (2 * Fintype.card δ * D + 1) ^ Fintype.card δ *
      (Fintype.card ι * Fintype.card κ + d) < ∑ i, ∑ j, f i j) :
    ∃ l : ι → κ → ℕ, (∀ i j, l i j ≤ f i j) ∧ 0 < (∑ i, ∑ j, l i j) ∧
      (∀ a, ∑ i, ∑ j, (l i j : ℤ) * w i j a = 0) ∧
      (∑ i, ∑ j, (l i j : ℝ) / (f i j : ℝ)) ≤ 1 :=
  Small.coarse f w D d _ (fun v ↦ shortZero v D) bd diff big

end EF
end
