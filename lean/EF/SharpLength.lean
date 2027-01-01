module
public import EF.SharpBlock

@[expose] public section
open Finset
open scoped Classical
namespace EF.Small
universe u v w
variable {ι : Type u} {κ : Type v} {δ : Type w} [Fintype ι] [Fintype κ] [Fintype δ]

/-- When no positive zero-sum subflow has unit charge or less, the number
of short blocks is at most the total charge minus one. -/
theorem strictLength (f : ι → κ → ℕ) (w : ι → κ → δ → ℤ) (D d : ℕ)
    (bd : ∀ i j a, |w i j a| ≤ (D : ℤ))
    (diff : ∀ a, |∑ i, ∑ j, (f i j : ℤ) * w i j a| ≤ (d : ℤ) * D)
    (pos : 0 < ∑ i, ∑ j, f i j)
    (heavy : ∀ l : ι → κ → ℕ, (∀ i j, l i j ≤ f i j) → 0 < (∑ i, ∑ j, l i j) →
      (∀ a, ∑ i, ∑ j, (l i j : ℤ) * w i j a = 0) →
      1 < (∑ i, ∑ j, (l i j : ℝ) / (f i j : ℝ))) :
    (∑ i, ∑ j, f i j) + d ≤
      (2 * Fintype.card δ * D + 1)^Fintype.card δ * (active f + d - 1) := by
  obtain ⟨p,padBound,padZero⟩ := padFlow f w D d diff
  let v (x : Copy f d) (a : δ) := spread f (fun i j => w i j a) (fun u => p u a) x
  have bound (x : Copy f d) (a : δ) : |v x a| ≤ (D : ℤ) := by
    rcases x with ⟨i,j,r⟩ | z
    · exact bd i j a
    exact padBound z a
  have zero (a : δ) : ∑ x, v x a = 0 := by
    unfold v
    rw [sum_all]
    simpa only [nsmul_eq_mul] using padZero a
  let L := (2 * Fintype.card δ * D + 1)^Fintype.card δ
  have big (T : Finset (Copy f d)) (ne : T.Nonempty) (z : ∀ a, ∑ x ∈ T, v x a = 0)
      (_ : T.card ≤ L) (pure : ∀ a : Fin d, Sum.inr a ∉ T) :
      1 < ∑ x ∈ T, charge f d x := by
    rw [← charge_selected f T pure]
    apply heavy (counts f T) (counts_le f T)
    · rw [counts_sum f T pure]
      exact card_pos.mpr ne
    intro a
    have eq := sum_selected f T pure (fun x => v x a) (fun i j => w i j a) (fun _ _ _ => rfl)
    simpa only [nsmul_eq_mul] using eq.symm.trans (z a)
  obtain ⟨k,hk,_,strict⟩ := charge_length v L
    (fun s => shortZero v D s (fun x _ => bound x)) big univ zero
  have lt := strict (genuine_univ d pos)
  rw [charge_sum,Nat.cast_lt] at lt
  rw [card_univ,num_copies] at hk
  exact hk.trans (Nat.mul_le_mul_left L (by omega))

end EF.Small
