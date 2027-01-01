module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Selecting a light zero-sum block

If the total length exceeds L times the total charge, some nonempty
zero-sum block of length at most L has charge strictly below one. Removing
a block of charge at least one preserves the strict inequality.
-/
@[expose] public section
namespace EF.Small
open Finset
universe u v
variable {β : Type u} {δ : Type v}

/-- This argument only needs a short block in each nonempty zero-sum
remainder. It does not require a prior choice of an entire partition. -/
theorem light (v : β → δ → ℤ) (c : β → ℝ) (L : ℕ)
    (extract : ∀ s : Finset β, s.Nonempty → (∀ a, ∑ x ∈ s, v x a = 0) →
      ∃ B ⊆ s, B.Nonempty ∧ (∀ a, ∑ x ∈ B, v x a = 0) ∧ B.card ≤ L)
    (s : Finset β) (zero : ∀ a, ∑ x ∈ s, v x a = 0)
    (big : (L : ℝ) * (∑ x ∈ s, c x) < s.card) :
    ∃ B ⊆ s, B.Nonempty ∧ (∀ a, ∑ x ∈ B, v x a = 0) ∧
      B.card ≤ L ∧ (∑ x ∈ B, c x) < 1 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have ne : s.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at big
      simp at big
    obtain ⟨B, sub, pos, z, size⟩ := extract s ne zero
    by_cases cheap : (∑ x ∈ B, c x) < 1
    · exact ⟨B, sub, pos, z, size, cheap⟩
    have rest (a : δ) : ∑ x ∈ s \ B, v x a = 0 := by
      have eq := sum_sdiff (f := fun x ↦ v x a) sub
      rwa [z, add_zero, zero] at eq
    have pay : (B.card : ℝ) ≤ (L : ℝ) * ∑ x ∈ B, c x :=
      (Nat.cast_le.mpr size).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_of_not_gt cheap))
    have less : (L : ℝ) * (∑ x ∈ s \ B, c x) < (s \ B).card := by
      rw [← sum_sdiff (f := c) sub, mul_add, ← card_sdiff_add_card_eq_card sub,
        Nat.cast_add] at big
      exact lt_of_add_lt_add_right ((add_le_add_right pay _).trans_lt big)
    obtain ⟨T, ts, ht⟩ := ih (s \ B) (sdiff_ssubset sub pos) rest less
    exact ⟨T, ts.trans sdiff_subset, ht⟩

end EF.Small
end
