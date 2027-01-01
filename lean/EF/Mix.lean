module
public import EF.PairRound
public import EF.MixCell

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace EF.Mix
universe u w z
variable {α : Type u} [DecidableEq α] {A B : Finset α}
variable {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → ℝ}
variable {X : ι → Finset α} {Y : κ → Finset α}
variable {P Q : ι → κ → Finset α} {f l : ι → κ → ℕ}

def candidate (B : Finset α) (P Q : ι → κ → Finset α) : Option (ι × κ) → Finset α
  | none => B
  | some (i,j) => (B \ Q i j) ∪ P i j

def probability (l f : ι → κ → ℕ) : Option (ι × κ) → ℝ
  | none => 1 - ∑ i, ∑ j, (l i j : ℝ) / f i j
  | some (i,j) => (l i j : ℝ) / f i j

theorem nonneg (budget : (∑ i, ∑ j, (l i j : ℝ) / f i j) ≤ 1) :
    ∀ t, 0 ≤ probability l f t := by
  rintro (_|⟨i,j⟩)
  · exact sub_nonneg.mpr budget
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem total (l f : ι → κ → ℕ) : ∑ t, probability l f t = 1 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  exact sub_add_cancel _ _

theorem scale {l f : ℕ} (le : l ≤ f) : (l : ℝ) / f * f = l := by
  by_cases zero : f = 0
  · have z : l = 0 := by omega
    simp [z]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr zero)

theorem avg_rows (px : Parts (A \ B) X)
    (cells : ∀ i j, Cell 𝓑 cost B (X i) (Y j) (P i j) (Q i j) (f i j))
    (le : ∀ i j, l i j ≤ f i j) (k : ι) :
    (∑ t, probability l f t * (candidate B P Q t ∩ X k).card) =
      (↑(∑ j, l k j) : ℝ) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [candidate,empty_row px,card_empty,Nat.cast_zero,mul_zero,zero_add,probability,
    fun i j => add_row px (cells i j),Nat.cast_ite,mul_ite]
  rw [sum_eq_single k]
  · simp [fun j => scale (le k j)]
  · intro i _ ne
    simp [ne]
  simp

theorem avg_cols (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (cells : ∀ i j, Cell 𝓑 cost B (X i) (Y j) (P i j) (Q i j) (f i j))
    (le : ∀ i j, l i j ≤ f i j) (k : κ) :
    (∑ t, probability l f t * (Y k \ candidate B P Q t).card) =
      (↑(∑ i, l i k) : ℝ) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [candidate,empty_col py,card_empty,Nat.cast_zero,mul_zero,zero_add,probability,
    fun i j => drop_col px py (cells i j),Nat.cast_ite,mul_ite]
  rw [sum_comm,sum_eq_single k]
  · simp [fun i => scale (le i k)]
  · intro j _ ne
    simp [ne]
  simp

/-- A subflow of total normalized mass at most one determines an integral
row/column target. Rounding realizes it in a single genuine basis. -/
theorem combine (val : Valued 𝓑 cost) (hb : B ∈ 𝓑)
    (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (cells : ∀ i j, Cell 𝓑 cost B (X i) (Y j) (P i j) (Q i j) (f i j))
    (cols : ∀ j, ∑ i, f i j = (Y j).card)
    (le : ∀ i j, l i j ≤ f i j) (budget : (∑ i, ∑ j, (l i j : ℝ) / f i j) ≤ 1) :
    ∃ D ∈ 𝓑, Between A B D ∧ (∀ i, (D ∩ X i).card = ∑ j, l i j) ∧
      (∀ j, (Y j \ D).card = ∑ i, l i j) ∧ cost D ≤ cost B := by
  have member : ∀ t, candidate B P Q t ∈ 𝓑 := by
    rintro (_|⟨i,j⟩)
    · exact hb
    exact (cells i j).basis
  have between : ∀ t, Between A B (candidate B P Q t) := by
    rintro (_|⟨i,j⟩)
    · exact Between.right _ _
    exact cell_between px py (cells i j)
  have cheap : ∀ t, cost (candidate B P Q t) ≤ cost B := by
    rintro (_|⟨i,j⟩)
    · exact le_rfl
    exact (cells i j).price
  have fit (j) : ∑ i, l i j ≤ (Y j).card :=
    (sum_le_sum fun i _ => le i j).trans_eq (cols j)
  obtain ⟨D,m,h,r,s,price⟩ := round val px py (candidate B P Q) member between
    (probability l f) (nonneg budget) (total l f) _ _ fit (avg_rows px cells le)
    (avg_cols px py cells le)
  have final := sum_le_sum (s := univ)
    (fun t _ => mul_le_mul_of_nonneg_left (cheap t) (nonneg budget t))
  rw [← sum_mul,total,one_mul] at final
  exact ⟨D,m,h,r,s,price.trans final⟩

end EF.Mix
end
