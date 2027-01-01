module
public import EF.JensenPair

/-! Equalization of an integer mean by repeated projected exchanges.
Every step decreases the sum of excesses and never increases the total
price. No convexity or real scalar structure is required. -/
@[expose] public section
namespace EF
open Finset Jensen
universe u v w z
variable {α : Type u} {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {ι : Type w} [Fintype ι] [DecidableEq ι] {β : Type z} [Fintype β]
  {𝓑 : Finset (Finset α)} {cost : Finset α → Γ} {d : Finset α → ι → ℕ}

/-- Balance the entire sample at no increase of its total cost. -/
theorem Projected.equalize (pr : Projected 𝓑 cost d) (C : β → Finset α)
    (hc : ∀ t, C t ∈ 𝓑) (q : ι → ℕ)
    (mean : ∀ i, ∑ t, d (C t) i = Fintype.card β * q i) :
    ∃ D : β → Finset α, (∀ t, D t ∈ 𝓑) ∧ (∀ t, d (D t) = q) ∧
      ∑ t, cost (D t) ≤ ∑ t, cost (C t) := by
  classical
  by_cases done : ∀ t, d (C t) = q
  · exact ⟨C,hc,done,le_rfl⟩
  obtain ⟨t,ne⟩ := not_forall.mp done
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨a,b,high,low⟩ := sides (f := fun t ↦ d (C t) i) (mean i) hi
  have ab : a ≠ b := by rintro rfl; exact (low.trans high).false
  obtain ⟨j,back,X,hX,Y,hY,fc,fd,le⟩ :=
    pr (C a) (hc a) (C b) (hc b) i (low.trans high)
  let P := swap C a b X Y
  have hp (s : β) : P s ∈ 𝓑 := by
    unfold P swap
    split_ifs
    · exact hX
    · exact hY
    exact hc s
  have hpmean (k : ι) : ∑ s, d (P s) k = Fintype.card β * q k := by
    obtain ⟨r,before,after⟩ := pairSums (fun A ↦ d A k) C ab X Y
    exact after.trans ((congrArg (· + r) (conserved fc fd k)).trans (before.symm.trans (mean k)))
  have less : ∑ s, excess q (d (P s)) < ∑ s, excess q (d (C s)) := by
    obtain ⟨r,before,after⟩ := pairSums (fun A ↦ excess q (d A)) C ab X Y
    exact after.trans_lt ((Nat.add_lt_add_right (drop q high low back fc fd) r).trans_eq before.symm)
  have price : ∑ s, cost (P s) ≤ ∑ s, cost (C s) := by
    obtain ⟨r,before,after⟩ := pairSums cost C ab X Y
    exact after.trans_le ((add_le_add_left le r).trans_eq before.symm)
  obtain ⟨D,hd,counts,bound⟩ := Projected.equalize pr P hp q hpmean
  exact ⟨D,hd,counts,bound.trans price⟩
termination_by ∑ t, excess q (d (C t))
decreasing_by exact less

/-- When the componentwise mean is integral, a genuine family member
attains these counts at cost at most the mean price. -/
theorem Projected.jensen [Nonempty β] (pr : Projected 𝓑 cost d) (C : β → Finset α)
    (hc : ∀ t, C t ∈ 𝓑) (q : ι → ℕ)
    (mean : ∀ i, ∑ t, d (C t) i = Fintype.card β * q i) :
    ∃ D ∈ 𝓑, d D = q ∧ Fintype.card β • cost D ≤ ∑ t, cost (C t) := by
  obtain ⟨D,hd,counts,bound⟩ := pr.equalize C hc q mean
  obtain ⟨a,_,low⟩ := exists_min_image univ (fun t ↦ cost (D t)) univ_nonempty
  have sum := sum_le_sum low
  rw [sum_const,card_univ] at sum
  exact ⟨D a,hd a,counts a,sum.trans bound⟩

end EF
