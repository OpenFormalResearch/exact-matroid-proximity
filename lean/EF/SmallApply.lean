module
public import EF.SmallCharge
public import EF.PadFlow

/-!
# Recovering a zero-sum submatrix from the padded copy set
The sufficient length test counts just the occupied cells. It includes
the padding labels on both sides of the test.
-/
@[expose] public section
namespace EF.Small
open Finset
universe u v w
variable {ι : Type u} {κ : Type v} {δ : Type w} [Fintype ι] [Fintype κ]

/-- A short-block theorem for this particular finite label type suffices.
The recovered submatrix is short and its total charge is strictly below one. -/
theorem fromShort (f : ι → κ → ℕ) (w : ι → κ → δ → ℤ) (D d L : ℕ)
    (short : ∀ (v : Copy f d → δ → ℤ) (s : Finset (Copy f d)),
      (∀ x ∈ s, ∀ a, |v x a| ≤ (D : ℤ)) → s.Nonempty → (∀ a, ∑ x ∈ s, v x a = 0) →
        ∃ B ⊆ s, B.Nonempty ∧ (∀ a, ∑ x ∈ B, v x a = 0) ∧ B.card ≤ L)
    (bd : ∀ i j a, |w i j a| ≤ (D : ℤ))
    (diff : ∀ a, |∑ i, ∑ j, (f i j : ℤ) * w i j a| ≤ (d : ℤ) * D)
    (big : L * (active f + d) < (∑ i, ∑ j, f i j) + d) :
    ∃ l : ι → κ → ℕ, (∀ i j, l i j ≤ f i j) ∧ 0 < (∑ i, ∑ j, l i j) ∧
      (∑ i, ∑ j, l i j) ≤ L ∧ (∀ a, ∑ i, ∑ j, (l i j : ℤ) * w i j a = 0) ∧
      (∑ i, ∑ j, (l i j : ℝ) / (f i j : ℝ)) < 1 := by
  obtain ⟨p, padBound, padZero⟩ := padFlow f w D d diff
  let v (x : Copy f d) (a : δ) := spread f (fun i j ↦ w i j a) (fun u ↦ p u a) x
  have bound (x : Copy f d) (a : δ) : |v x a| ≤ (D : ℤ) := by
    rcases x with ⟨i, j, r⟩ | u
    · exact bd i j a
    exact padBound u a
  have zero (a : δ) : (∑ x, v x a) = 0 := by
    unfold v
    rw [sum_all]
    simpa only [nsmul_eq_mul] using padZero a
  have enough : (L : ℝ) * (∑ x, charge f d x) < ((univ : Finset (Copy f d)).card : ℝ) := by
    rw [charge_sum, ← Nat.cast_mul, card_univ, num_copies]
    exact Nat.cast_lt.mpr big
  obtain ⟨B, _, pos, z, size, cheap⟩ := light v (charge f d) L
    (fun s ↦ short v s (fun x _ ↦ bound x)) univ zero enough
  have pure := original_only f B cheap
  have count := counts_sum f B pure
  refine ⟨counts f B, counts_le f B, count.symm ▸ card_pos.mpr pos, count.trans_le size,
    fun a ↦ ?_, (charge_selected f B pure).trans_lt cheap⟩
  have eq := sum_selected f B pure (fun x ↦ v x a) (fun i j ↦ w i j a) (fun _ _ _ ↦ rfl)
  simpa only [nsmul_eq_mul] using eq.symm.trans (z a)

/-- Coarse threshold suitable for direct use with an exact flow. -/
theorem coarse (f : ι → κ → ℕ) (w : ι → κ → δ → ℤ) (D d L : ℕ)
    (short : ∀ (v : Copy f d → δ → ℤ) (s : Finset (Copy f d)),
      (∀ x ∈ s, ∀ a, |v x a| ≤ (D : ℤ)) → s.Nonempty → (∀ a, ∑ x ∈ s, v x a = 0) →
        ∃ B ⊆ s, B.Nonempty ∧ (∀ a, ∑ x ∈ B, v x a = 0) ∧ B.card ≤ L)
    (bd : ∀ i j a, |w i j a| ≤ (D : ℤ))
    (diff : ∀ a, |∑ i, ∑ j, (f i j : ℤ) * w i j a| ≤ (d : ℤ) * D)
    (big : L * (Fintype.card ι * Fintype.card κ + d) < ∑ i, ∑ j, f i j) :
    ∃ l : ι → κ → ℕ, (∀ i j, l i j ≤ f i j) ∧ 0 < (∑ i, ∑ j, l i j) ∧
      (∀ a, ∑ i, ∑ j, (l i j : ℤ) * w i j a = 0) ∧
      (∑ i, ∑ j, (l i j : ℝ) / (f i j : ℝ)) ≤ 1 := by
  have bound := Nat.mul_le_mul_left L (Nat.add_le_add_right (active_le f) d)
  obtain ⟨l, le, pos, _, zero, cheap⟩ := fromShort f w D d L short bd diff
    ((bound.trans_lt big).trans_le (Nat.le_add_right _ _))
  exact ⟨l, le, pos, zero, cheap.le⟩

end EF.Small
end
