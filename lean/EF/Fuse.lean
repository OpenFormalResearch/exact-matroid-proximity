module
public import EF.FuseMove

@[expose] public section
namespace EF
universe u v w
variable {α : Type u} {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {ι : Type w} [DecidableEq ι]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → Γ} {d : Finset α → ι → ℕ}

/-- Aggregating one singleton label preserves valuated exchange on group counts.
Choosing best representatives is internal and adds no hypotheses. -/
theorem Projected.merge (pr : Projected 𝓑 cost d) {a b : ι}
    (ne : a ≠ b) (small : ∀ C ∈ 𝓑, d C a ≤ 1) : Projected 𝓑 cost (fuse d a b) := by
  intro C hc D hd i pos
  obtain ⟨U,hu,ecu,cu⟩ := Fusion.best hc cost d a b
  obtain ⟨V,hv,edv,dv⟩ := Fusion.best hd cost d a b
  rw [← ecu,← edv] at pos ⊢
  obtain ⟨x,eq,hx⟩ := Fusion.lift_surplus ne pos
  rw [← eq]
  obtain ⟨j,neg,R,hr,S,hs,u,v,p⟩ := Fusion.move pr ne small hu hv hx
  exact ⟨j,neg,R,hr,S,hs,u,v,p.trans (add_le_add cu dv)⟩

end EF
