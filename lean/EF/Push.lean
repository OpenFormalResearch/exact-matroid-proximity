module
public import EF.PushProject
public import EF.Fuse

/-! A valuated family projects to exchangeable group counts, with
witnesses in the original family and no increase in the joint cost. -/
@[expose] public section
namespace EF
open Finset
universe u v w

theorem Valued.projected {α : Type u} [DecidableEq α]
    {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {ι : Type w} [DecidableEq ι] {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
    (val : Valued 𝓑 cost) (g : α → ι) : Projected 𝓑 cost (counts g) := by
  apply Push.project _ val g
  intro d pr a b ne small
  exact pr.merge ne small

end EF
