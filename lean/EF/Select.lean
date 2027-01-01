module
public import EF.SelectMin

/-! A common additive perturbation produces monotone choices on all
allowed and forced domains. A single exchange is enough, so the
tie-breaking weights need only distinguish individual elements. -/
@[expose] public section
namespace EF
open Finset
universe u v
variable {α : Type u} [DecidableEq α]
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
  {A B C D U V U' V' : Finset α} {w : α → ℕ} {x y : α}

namespace Selection

/-- Only the support of the finite family needs point labels. -/
def Labels (𝓑 : Finset (Finset α)) (w : α → ℕ) : Prop :=
  ∀ x ∈ 𝓑.biUnion id, ∀ y ∈ 𝓑.biUnion id, w x = w y → x = y

theorem labels (𝓑 : Finset (Finset α)) : ∃ w, Labels 𝓑 w := by
  let S := 𝓑.biUnion id
  let f := Fintype.equivFin ↥S
  refine ⟨fun x ↦ if h : x ∈ S then (f ⟨x,h⟩).val else 0,?_⟩
  intro x hx y hy eq
  change x ∈ S at hx
  change y ∈ S at hy
  simp only [dite_eq_left hx,dite_eq_left hy] at eq
  exact congrArg Subtype.val (f.injective (Fin.val_injective eq))

theorem replace_sum (w : α → ℕ) (hx : x ∈ C) (hy : y ∉ C) :
    (∑ e ∈ insert y (C.erase x), w e) + w x = (∑ e ∈ C, w e) + w y := by
  rw [sum_insert (fun h ↦ hy (mem_erase.mp h).2),add_assoc,sum_erase_add _ _ hx,add_comm]

theorem prices {c d c' d' : Γ} (hc : c ≤ c') (hd : d ≤ d') (le : c' + d' ≤ c + d) :
    c' = c ∧ d' = d :=
  ⟨le_antisymm (le_of_add_le_add_right ((add_le_add_right hd c').trans le)) hc,
    le_antisymm (le_of_add_le_add_left ((add_le_add_left hc d').trans le)) hd⟩

/-- Shrink the allowed domain and relax the forced subset simultaneously.
An unforced chosen point survives if it is still allowed. -/
theorem Best.survive (h : Best 𝓑 cost w A B U V C) (g : Best 𝓑 cost w A B U' V' D)
    (val : Valued 𝓑 cost) (inj : Labels 𝓑 w)
    (shrink : U' ⊆ U) (relax : V ⊆ V') (hx : x ∈ C)
    (free : x ∉ B \ V) (allow : x ∈ B ∪ U') : x ∈ D := by
  by_contra out
  obtain ⟨y,hy,m,n,le⟩ := val C h.fit.mem D g.fit.mem x (mem_sdiff.mpr ⟨hx,out⟩)
  obtain ⟨yd,yc⟩ := mem_sdiff.mp hy
  have cy := h.fit.swap free (union_subset_union (Subset.refl _) shrink (g.fit.allowed yd)) m
  have yf : y ∉ B \ V' := fun f ↦ yc (h.fit.forced (sdiff_subset_sdiff (Subset.refl _) relax f))
  have dx := g.fit.swap yf allow n
  obtain ⟨ce,de⟩ := prices (h.cheap _ cy) (g.cheap _ dx) le
  have cnear := h.close _ cy ce
  have dnear := g.close _ dx de
  have cp := replace_sum (penalty A) hx yc
  have dp := replace_sum (penalty A) yd out
  have clight := h.light _ cy ce (by omega)
  have dlight := g.light _ dx de (by omega)
  have cw := replace_sum w hx yc
  have dw := replace_sum w yd out
  have xy : x = y := inj x (mem_biUnion.mpr ⟨C,h.fit.mem,hx⟩)
    y (mem_biUnion.mpr ⟨D,g.fit.mem,yd⟩) (by omega)
  exact yc (xy ▸ hx)

end Selection

theorem select (val : Valued 𝓑 cost) (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (opt : ∀ C ∈ 𝓑, cost A ≤ cost C) (same : ∀ C ∈ 𝓑, C.card = B.card) :
    ∃ G, Selector 𝓑 cost A B G := by
  obtain ⟨w,inj⟩ := Selection.labels 𝓑
  let G := fun U V ↦ (Selection.best hb cost w A U V).choose
  have h (U V) : Selection.Best 𝓑 cost w A B U V (G U V) :=
    (Selection.best hb cost w A U V).choose_spec
  refine ⟨G,fun U V ↦ (h U V).fit.mem,fun U V ↦ (h U V).fit.allowed,
    fun U V ↦ (h U V).fit.forced,fun U V ↦ (h U V).cheap _ (Selection.baseline hb U V),
    (h A B).root ha opt same,?_,?_⟩
  · intro U' U sub V x hx
    obtain ⟨xc,allow⟩ := mem_inter.mp hx
    by_cases xf : x ∈ B \ V
    · exact (h U' V).fit.forced xf
    exact (h U V).survive (h U' V) val inj sub (Subset.refl _) xc xf allow
  intro V' V sub U x hx
  by_cases xf : x ∈ B \ V'
  · exact mem_union_right _ xf
  exact mem_union_left _ ((h U V').survive (h U V) val inj (Subset.refl _) sub hx xf
    ((h U V').fit.allowed hx))

end EF
