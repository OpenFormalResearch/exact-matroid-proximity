module
public import EF.Nearby
public import EF.SharpLength

@[expose] public section
open Finset
open scoped Classical
namespace EF
universe u w v
variable {ι : Type w} {δ : Type v} [Fintype ι]

namespace Small

theorem off_diag {f : ι → ι → ℕ} (diag : ∀ i, f i i = 0) :
    active f ≤ Fintype.card ι * (Fintype.card ι - 1) := by
  let h := fun i j => if f i j = 0 then 0 else (1 : ℕ)
  have row (i) : ∑ j, h i j ≤ Fintype.card ι - 1 := by
    have e := sum_erase_add univ (h i) (mem_univ i)
    have z : h i i = 0 := ite_eq_left (diag i)
    rw [z,add_zero] at e
    rw [← e]
    apply le_trans (b := ∑ _ ∈ univ.erase i, (1 : ℕ))
    · apply sum_le_sum
      intro j _
      unfold h
      split <;> omega
    simp [card_erase_of_mem]
  have t := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_const,card_univ,smul_eq_mul] at t
  exact t

theorem no_diag {f : ι → ι → ℕ} (u : ι → δ → ℤ)
    (heavy : ∀ l : ι → ι → ℕ, (∀ i j, l i j ≤ f i j) → 0 < (∑ i, ∑ j, l i j) →
      (∀ a, ∑ i, ∑ j, (l i j : ℤ) * (u i a - u j a) = 0) →
      1 < (∑ i, ∑ j, (l i j : ℝ) / (f i j : ℝ))) :
    ∀ k, f k k = 0 := by
  intro k
  by_contra ne
  let l (i j : ι) : ℕ := if i = k then (if j = k then f i j else 0) else 0
  have le (i j : ι) : l i j ≤ f i j := by
    unfold l
    split_ifs <;> omega
  have pos : 0 < ∑ i, ∑ j, l i j := by
    rw [sum_eq_single k]
    · simpa [l] using Nat.pos_of_ne_zero ne
    · intro i _ h
      simp [l,h]
    simp
  have zero (a : δ) : ∑ i, ∑ j, (l i j : ℤ) * (u i a - u j a) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : i = k
    · subst i
      simp [l,ite_mul]
    simp [l,h]
  have price := heavy l le pos zero
  rw [sum_eq_single k] at price
  · simp [l,ite_div,Nat.cast_ne_zero.mpr ne] at price
  · intro i _ h
    simp [l,h]
  simp

end Small

variable {α : Type u} [DecidableEq α] [Fintype δ]
variable {A B : Finset α} {𝓑 : Finset (Finset α)} {cost : Finset α → ℝ}
variable {X Y : ι → Finset α} {W : α → δ → ℤ} {u : ι → δ → ℤ}

/-- A refined one-sided distance, measured with a single dictionary and
its coordinate diameter. Shared labels cannot carry any flow at a closest
minimum. Every padding entry is counted toward the total length. -/
theorem sharpDistance (val : Valued 𝓑 cost) (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (opt : ∀ C ∈ 𝓑, cost A ≤ cost C)
    (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (wx : ∀ i, ∀ e ∈ X i, W e = u i) (wy : ∀ j, ∀ e ∈ Y j, W e = u j)
    (D d : ℕ) (bd : ∀ i j a, |u i a - u j a| ≤ (D : ℤ))
    (diff : ∀ a, |(∑ e ∈ A, W e a) - (∑ e ∈ B, W e a)| ≤ (d : ℤ) * D)
    (near : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, W e a) = ∑ e ∈ B, W e a) →
      cost C ≤ cost B → (A \ B).card ≤ (A \ C).card) :
    (A \ B).card ≤ (2 * Fintype.card δ * D + 1)^Fintype.card δ *
      (Fintype.card ι * (Fintype.card ι - 1) + d - 1) - d := by
  by_cases pos : 0 < (A \ B).card
  swap
  · omega
  obtain ⟨P,Q,f,cells,rows,cols⟩ := val.exactFlow ha hb opt px py
  have total : ∑ i, ∑ j, f i j = (A \ B).card :=
    (sum_congr rfl (fun i _ => rows i)).trans px.total
  have diff' (a) : |∑ i, ∑ j, (f i j : ℤ) * (u i a - u j a)| ≤ (d : ℤ) * D := by
    rw [weightDiff px py wx wy rows cols a]
    exact diff a
  have heavy (l : ι → ι → ℕ) (le : ∀ i j, l i j ≤ f i j) (nonempty : 0 < ∑ i, ∑ j, l i j)
      (zero : ∀ a, ∑ i, ∑ j, (l i j : ℤ) * (u i a - u j a) = 0) :
      1 < ∑ i, ∑ j, (l i j : ℝ) / (f i j : ℝ) := by
    by_contra! cheap
    obtain ⟨C,m,eq,p,lt⟩ := improve val hb px py wx wy cells cols le nonempty zero cheap
    exact lt.not_ge (near C m eq p)
  have sparse := Small.off_diag (Small.no_diag u heavy)
  have fp := total.trans_gt pos
  have len := Small.strictLength f (fun i j a => u i a - u j a) D d bd diff' fp heavy
  rw [total] at len
  have bound := Nat.mul_le_mul_left ((2*Fintype.card δ*D+1)^Fintype.card δ)
    (Nat.sub_le_sub_right (Nat.add_le_add_right sparse d) 1)
  exact Nat.le_sub_of_add_le (len.trans bound)

end EF
