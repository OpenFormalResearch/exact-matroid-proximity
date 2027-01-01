module
public import EF.FlowHall

/-! Each matched row unit displaces a capacity unit to a demand unit.
Both maps out of the row copies are injective. -/
@[expose] public section
namespace EF.Flow
open Finset
universe u v
variable {ι : Type u} {κ : Type v} {a : ι → ℕ} {b : κ → ℕ} {r : ι → κ → ℕ}

theorem route {m : Left a r → Right b r} (inj : Function.Injective m)
    (join : ∀ z, adjacency z (m z)) :
    ∃ e : Copy a → Arc r, ∃ y : Copy a → Copy b,
      Function.Injective e ∧ Function.Injective y ∧
      (∀ x, x.1 = (e x).1.1) ∧ ∀ x, (e x).1.2 = (y x).1 := by
  have row (x : Copy a) : ∃ d : Arc r, m (.inl x) = .inl d ∧ x.1 = d.1.1 := by
    have h := join (.inl x)
    cases eq : m (.inl x) with
    | inl d => rw [eq] at h; exact ⟨d,rfl,h⟩
    | inr c => rw [eq] at h; exact False.elim h
  obtain ⟨e,he⟩ := Classical.axiomOfChoice row
  have ei : Function.Injective e := by
    intro x x' same
    have eq : m (.inl x) = m (.inl x') := by rw [(he x).1,(he x').1,same]
    exact Sum.inl.inj (inj eq)
  have col (x : Copy a) : ∃ c : Copy b, m (.inr (e x)) = .inr c ∧ (e x).1.2 = c.1 := by
    have h := join (.inr (e x))
    cases eq : m (.inr (e x)) with
    | inl d =>
      rw [eq] at h
      have dup : m (.inl x) = m (.inr (e x)) := by
        rw [(he x).1,eq]
        exact congrArg Sum.inl (show e x = d from h)
      cases inj dup
    | inr c => rw [eq] at h; exact ⟨c,rfl,h⟩
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice col
  have yi : Function.Injective y := by
    intro x x' same
    have eq : m (.inr (e x)) = m (.inr (e x')) := by rw [(hy x).1,(hy x').1,same]
    exact ei (Sum.inr.inj (inj eq))
  exact ⟨e,y,ei,yi,fun x ↦ (he x).2,fun x ↦ (hy x).2⟩

theorem full [Fintype ι] [Fintype κ] {y : Copy a → Copy b}
    (yi : Function.Injective y) (total : ∑ i, a i = ∑ j, b j) : Function.Bijective y := by
  refine (Fintype.bijective_iff_injective_and_card y).mpr ⟨yi,?_⟩
  rw [card_copy,card_copy,total]

end EF.Flow
