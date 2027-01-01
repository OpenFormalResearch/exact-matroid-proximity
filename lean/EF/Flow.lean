module
public import EF.FlowCount

/-! Integral transportation from all rectangular cut inequalities. -/
@[expose] public section
namespace EF
open Finset
universe u v

theorem transport {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (a : ι → ℕ) (b : κ → ℕ) (r : ι → κ → ℕ)
    (total : ∑ i, a i = ∑ j, b j)
    (cut : ∀ I : Finset ι, ∀ J : Finset κ,
      ∑ i ∈ I, a i ≤ (∑ i ∈ I, ∑ j ∈ J, r i j) + ∑ j ∈ Jᶜ, b j) :
    ∃ f : ι → κ → ℕ, (∀ i j, f i j ≤ r i j) ∧
      (∀ i, ∑ j, f i j = a i) ∧ ∀ j, ∑ i, f i j = b j := by
  obtain ⟨m,inj,join⟩ := Flow.matching cut
  obtain ⟨e,y,ei,yi,row,col⟩ := Flow.route inj join
  exact ⟨fun i j ↦ (Flow.cell y i j).card,Flow.capacity ei row col,
    Flow.rows_exact y,Flow.cols_exact (Flow.full yi total)⟩

end EF
