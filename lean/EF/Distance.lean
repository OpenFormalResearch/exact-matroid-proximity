module
public import EF.Mix
public import EF.Small
public import EF.Weight

@[expose] public section
open Finset
namespace EF
universe u w z v
variable {α : Type u} [DecidableEq α] {δ : Type v}
variable {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
variable {A B : Finset α} {𝓑 : Finset (Finset α)} {cost : Finset α → ℝ}
variable {X : ι → Finset α} {Y : κ → Finset α}
variable {W : α → δ → ℤ} {u : ι → δ → ℤ} {v : κ → δ → ℤ}
variable {P Q : ι → κ → Finset α} {f l : ι → κ → ℕ}

/-- Progress from a nonempty zero-sum subflow carrying at most unit charge. -/
theorem improve (val : Valued 𝓑 cost) (hb : B ∈ 𝓑)
    (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (wx : ∀ i, ∀ e ∈ X i, W e = u i) (wy : ∀ j, ∀ e ∈ Y j, W e = v j)
    (cells : ∀ i j, Cell 𝓑 cost B (X i) (Y j) (P i j) (Q i j) (f i j))
    (cols : ∀ j, ∑ i, f i j = (Y j).card)
    (le : ∀ i j, l i j ≤ f i j) (pos : 0 < ∑ i, ∑ j, l i j)
    (zero : ∀ a, ∑ i, ∑ j, (l i j : ℤ) * (u i a - v j a) = 0)
    (budget : (∑ i, ∑ j, (l i j : ℝ) / f i j) ≤ 1) :
    ∃ C ∈ 𝓑, (∀ a, (∑ e ∈ C, W e a) = ∑ e ∈ B, W e a) ∧
      cost C ≤ cost B ∧ (A \ C).card < (A \ B).card := by
  obtain ⟨C,m,bt,rs,cs,p⟩ := Mix.combine val hb px py cells cols le budget
  obtain ⟨same,lt⟩ := weightCloser px py wx wy bt.lo bt.hi rs cs pos zero
  exact ⟨C,m,same,p,lt⟩

/-- Proximity in terms of the actual numbers of chosen weight labels. -/
theorem typedDistance [Fintype δ]
    (val : Valued 𝓑 cost) (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (opt : ∀ C ∈ 𝓑, cost A ≤ cost C)
    (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (wx : ∀ i, ∀ e ∈ X i, W e = u i) (wy : ∀ j, ∀ e ∈ Y j, W e = v j)
    (D d : ℕ) (bd : ∀ i j a, |u i a - v j a| ≤ (D : ℤ))
    (diff : ∀ a, |(∑ e ∈ A, W e a) - (∑ e ∈ B, W e a)| ≤ (d : ℤ) * D)
    (near : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, W e a) = ∑ e ∈ B, W e a) →
      cost C ≤ cost B → (A \ B).card ≤ (A \ C).card) :
    (A \ B).card ≤ (2 * Fintype.card δ * D + 1)^Fintype.card δ *
      (Fintype.card ι * Fintype.card κ + d) := by
  obtain ⟨P,Q,f,cells,rows,cols⟩ := val.exactFlow ha hb opt px py
  have total : ∑ i, ∑ j, f i j = (A \ B).card :=
    (sum_congr rfl (fun i _ => rows i)).trans px.total
  have diff' (a) : |∑ i, ∑ j, (f i j : ℤ) * (u i a - v j a)| ≤ (d : ℤ) * D := by
    rw [weightDiff px py wx wy rows cols a]
    exact diff a
  by_contra! big
  rw [← total] at big
  obtain ⟨l,le,pos,zero,budget⟩ := smallBlock f (fun i j a => u i a - v j a)
    D d bd diff' big
  obtain ⟨C,m,eq,p,lt⟩ := improve val hb px py wx wy cells cols le pos zero budget
  exact lt.not_ge (near C m eq p)

end EF
