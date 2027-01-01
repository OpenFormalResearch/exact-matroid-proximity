module
public import EF.Pad
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Padding the sum of an integral exchange flow

Each cell contributes its vector with multiplicity f i j. The coordinate
bound on their total is both necessary and sufficient to cancel the flow
with exactly d columns in the integer box of radius D.
-/

@[expose] public section
namespace EF
open Finset
universe u v w
variable {ι : Type u} {κ : Type v} {δ : Type w} [Fintype ι] [Fintype κ]

/-- Apply the splitting lemma to the negative sum of the original flow. -/
theorem padFlow (f : ι → κ → ℕ) (w : ι → κ → δ → ℤ) (D d : ℕ)
    (diff : ∀ a, |∑ i, ∑ j, (f i j : ℤ) * w i j a| ≤ (d : ℤ)*D) :
    ∃ p : Fin d → δ → ℤ, (∀ i a, |p i a| ≤ (D : ℤ)) ∧
      ∀ a, (∑ i, ∑ j, (f i j : ℤ) * w i j a) + (∑ i, p i a) = 0 := by
  let z (a : δ) := -(∑ i, ∑ j, (f i j : ℤ) * w i j a)
  have h (a : δ) : |z a| ≤ (d : ℤ)*D := by
    simpa only [z, abs_neg] using diff a
  obtain ⟨p,hp,hs⟩ := pad z D d h
  exact ⟨p,hp,fun a => by rw [hs]; exact add_neg_cancel _⟩

/-- The exact box condition, including zero columns and radius zero. -/
theorem padFlow_iff (f : ι → κ → ℕ) (w : ι → κ → δ → ℤ) (D d : ℕ) :
    (∃ p : Fin d → δ → ℤ, (∀ i a, |p i a| ≤ (D : ℤ)) ∧
      ∀ a, (∑ i, ∑ j, (f i j : ℤ) * w i j a) + (∑ i, p i a) = 0) ↔
    ∀ a, |∑ i, ∑ j, (f i j : ℤ) * w i j a| ≤ (d : ℤ)*D := by
  refine ⟨?_,padFlow f w D d⟩
  rintro ⟨p,hp,hs⟩ a
  rw [eq_neg_of_add_eq_zero_left (hs a), abs_neg]
  calc
    _ ≤ ∑ i, |p i a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, (D : ℤ) := sum_le_sum fun i _ => hp i a
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

variable [Fintype δ]

/-- For positive radius D, the ceiling of the maximum coordinate magnitude
divided by D. The supremum of the empty family of naturals is zero. -/
def padDistance (z : δ → ℤ) (D : ℕ) : ℕ :=
  (univ.sup (fun a => (z a).natAbs) + D - 1) / D

theorem padDistance_le_iff (z : δ → ℤ) {D : ℕ} (pos : 0 < D) (d : ℕ) :
    padDistance z D ≤ d ↔ ∀ a, |z a| ≤ (d : ℤ)*D := by
  have ceil (n : ℕ) : (n + D - 1) / D ≤ d ↔ n ≤ d * D := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
    omega
  rw [padDistance, ceil, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun a => ?_
  rw [← Int.ofNat_le, Int.natCast_natAbs, Nat.cast_mul]

/-- The precise minimum number of auxiliary columns for a given flow. -/
theorem padFlow_distance (f : ι → κ → ℕ) (w : ι → κ → δ → ℤ)
    {D : ℕ} (pos : 0 < D) (d : ℕ) :
    (∃ p : Fin d → δ → ℤ, (∀ i a, |p i a| ≤ (D : ℤ)) ∧
      ∀ a, (∑ i, ∑ j, (f i j : ℤ) * w i j a) + (∑ i, p i a) = 0) ↔
    padDistance (fun a => ∑ i, ∑ j, (f i j : ℤ) * w i j a) D ≤ d :=
  (padFlow_iff f w D d).trans (padDistance_le_iff _ pos d).symm

end EF
end
