module
public import EF.Segment
public import Mathlib.Basic.Real.Basic

@[expose] public section
open Finset
open scoped Classical
namespace EF.Mix
universe u w z
variable {α : Type u} [DecidableEq α] {A B P Q : Finset α}
variable {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → ℝ}
variable {X : ι → Finset α} {Y : κ → Finset α}
variable {i : ι} {j : κ} {r : ℕ}

theorem cell_between (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (h : Cell 𝓑 cost B (X i) (Y j) P Q r) :
    Between A B ((B \ Q) ∪ P) := by
  constructor
  · intro e he
    obtain ⟨ha,hb⟩ := mem_inter.mp he
    have nq : e ∉ Q := fun eq => (mem_sdiff.mp (py.block_subset j (h.drop_sub eq))).2 ha
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hb,nq⟩))
  exact union_subset (sdiff_subset.trans subset_union_right)
    (h.add_sub.trans ((px.block_subset i).trans (sdiff_subset.trans subset_union_left)))

theorem empty_row (px : Parts (A \ B) X) (k : ι) : B ∩ X k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hb,hx⟩ := mem_inter.mp he
  exact (mem_sdiff.mp (px.block_subset k hx)).2 hb

theorem empty_col (py : Parts (B \ A) Y) (k : κ) : Y k \ B = ∅ :=
  sdiff_eq_empty_iff_subset.mpr ((py.block_subset k).trans sdiff_subset)

omit [Fintype κ] in
theorem add_row (px : Parts (A \ B) X)
    (h : Cell 𝓑 cost B (X i) (Y j) P Q r) (k : ι) :
    (((B \ Q) ∪ P) ∩ X k).card = if i = k then r else 0 := by
  have part : ((B \ Q) ∪ P) ∩ X k = P ∩ X k := by
    ext e
    rw [mem_inter,mem_inter,mem_union]
    constructor
    · rintro ⟨m,ex⟩
      have nb := (mem_sdiff.mp (px.block_subset k ex)).2
      exact ⟨m.resolve_left (fun bad => nb (mem_sdiff.mp bad).1),ex⟩
    exact fun z => ⟨.inr z.1,z.2⟩
  rw [part]
  by_cases ik : i = k
  · subst k
    rw [inter_eq_left.mpr h.add_sub,ite_eq_left rfl,h.add_size]
  rw [ite_eq_right ik,card_eq_zero]
  exact disjoint_iff_inter_eq_empty.mp ((px.separated i k ik).mono_left h.add_sub)

theorem drop_col (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (h : Cell 𝓑 cost B (X i) (Y j) P Q r) (k : κ) :
    (Y k \ ((B \ Q) ∪ P)).card = if j = k then r else 0 := by
  have part : Y k \ ((B \ Q) ∪ P) = Q ∩ Y k := by
    ext e
    rw [mem_sdiff,mem_inter,mem_union]
    constructor
    · rintro ⟨ey,m⟩
      have hb := (mem_sdiff.mp (py.block_subset k ey)).1
      exact ⟨by_contra fun nq => m (.inl (mem_sdiff.mpr ⟨hb,nq⟩)),ey⟩
    rintro ⟨eq,ey⟩
    refine ⟨ey,?_⟩
    rintro (m|ep)
    · exact (mem_sdiff.mp m).2 eq
    exact disjoint_left.mp (apart px py i k) (h.add_sub ep) ey
  rw [part]
  by_cases jk : j = k
  · subst k
    rw [inter_eq_left.mpr h.drop_sub,ite_eq_left rfl,h.drop_size]
  rw [ite_eq_right jk,card_eq_zero]
  exact disjoint_iff_inter_eq_empty.mp ((py.separated j k jk).mono_left h.drop_sub)

end EF.Mix
