module
public import EF.LPStep
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Covering varying coordinates by exchange directions

Take a minimum-size family of directions meeting every varying coordinate.
Each selected direction has a coordinate where it is the only selected
direction that is nonzero. Consequently its image under the weight map
cannot occur with nonzero coefficient in a dependence of the selected
images. There are at most as many selected directions as weight rows.
-/
@[expose] public section
namespace EF.LP
open Finset
open scoped Classical
universe u v w

namespace Span
variable {α : Type u} {δ : Type v} {β : Type w} [Fintype δ] [Fintype β]

/-- A nontrivial dependence extended by zero away from its index set. -/
theorem relation (v : β → δ → ℝ) (T : Finset β) (big : Fintype.card δ < T.card) :
    ∃ z : β → ℝ, (∃ i ∈ T, z i ≠ 0) ∧ (∀ i ∉ T, z i = 0) ∧
      ∀ a, ∑ i, z i * v i a = 0 := by
  have dep : ¬ LinearIndependent ℝ (fun i : T ↦ v i) := by
    intro lin
    have le := lin.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi] at le
    exact big.not_ge le
  obtain ⟨g, zero, i, nz⟩ := Fintype.not_linearIndependent_iff.mp dep
  let z : β → ℝ := fun i ↦ if hi : i ∈ T then g ⟨i, hi⟩ else 0
  have val (i : T) : z i = g i := dite_eq_left i.property
  have off (i : β) (hi : i ∉ T) : z i = 0 := dite_eq_right hi
  refine ⟨z, ⟨i, i.property, (val i).symm ▸ nz⟩, off, ?_⟩
  intro a
  have eq := congrFun zero a
  rw [Finset.sum_apply a univ (fun j : T ↦ g j • v j)] at eq
  rw [← sum_subset (subset_univ T) (fun j _ h ↦ by rw [off j h, zero_mul]),
    ← sum_coe_sort]
  simp only [val]
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using eq

variable [Fintype α]

/-- Under injectivity on the direction span, a coordinate cover can be
thinned to at most the dimension of the target. -/
theorem cover (S : Finset α) (v : β → α → ℝ) (w : α → δ → ℤ)
    (support : ∀ e ∈ S, ∃ i, v i e ≠ 0)
    (inj : ∀ z : β → ℝ, (∀ a, (∑ e, (∑ i, z i * v i e) * (w e a : ℝ)) = 0) →
      ∀ e, (∑ i, z i * v i e) = 0) :
    ∃ T : Finset β, T.card ≤ Fintype.card δ ∧ ∀ e ∈ S, ∃ i ∈ T, v i e ≠ 0 := by
  let covers (T : Finset β) : Prop := ∀ e ∈ S, ∃ i ∈ T, v i e ≠ 0
  let family := univ.powerset.filter covers
  have mem (T : Finset β) : T ∈ family ↔ covers T :=
    mem_filter.trans (and_iff_right (mem_powerset.mpr (subset_univ _)))
  have full : univ ∈ family := by
    apply (mem _).mpr
    intro e he
    obtain ⟨i, hi⟩ := support e he
    exact ⟨i, mem_univ _, hi⟩
  obtain ⟨T, ht, best⟩ := family.exists_min_image card ⟨univ, full⟩
  have hit := (mem T).mp ht
  refine ⟨T, ?_, hit⟩
  by_contra small
  let y (i : β) (a : δ) := ∑ e, v i e * (w e a : ℝ)
  obtain ⟨z, ⟨i, hi, nz⟩, off, zero⟩ := relation y T (lt_of_not_ge small)
  have kernel : ∀ e, (∑ j, z j * v j e) = 0 := by
    apply inj z
    intro a
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact zero a
  have reduced : covers (T.erase i) := by
    intro e he
    obtain ⟨j, hj, visible⟩ := hit e he
    by_cases ji : j = i
    · subst j
      by_contra lost
      have skip (k : β) (_ : k ∈ univ) (ki : k ≠ i) : z k * v k e = 0 := by
        by_cases hk : k ∈ T
        · have miss : v k e = 0 :=
            by_contra fun h ↦ lost ⟨k, mem_erase.mpr ⟨ki, hk⟩, h⟩
          rw [miss, mul_zero]
        rw [off k hk, zero_mul]
      have eq := kernel e
      rw [sum_eq_single_of_mem i (mem_univ _) skip] at eq
      exact (mul_ne_zero nz visible) eq
    exact ⟨j, mem_erase.mpr ⟨ji, hj⟩, visible⟩
  exact (card_erase_lt_of_mem hi).not_ge (best _ ((mem _).mpr reduced))

end Span

/-- Each exchange direction touches at most two labels. -/
theorem pair_card {α : Type u} {δ : Type v} [Fintype α] [DecidableEq α] [Fintype δ]
    (S : Finset α) (f : ↥S → α) (ne : ∀ i : ↥S, i.val ≠ f i) (w : α → δ → ℤ)
    (inj : ∀ z : ↥S → ℝ,
      (∀ a, (∑ e, (∑ i : ↥S, z i * pair i.val (f i) e) * (w e a : ℝ)) = 0) →
      ∀ e, (∑ i : ↥S, z i * pair i.val (f i) e) = 0) :
    S.card ≤ 2 * Fintype.card δ := by
  let v (i : ↥S) (e : α) := pair i.val (f i) e
  have all (e : α) (he : e ∈ S) : ∃ i, v i e ≠ 0 := by
    have n : e ≠ f ⟨e, he⟩ := ne ⟨e, he⟩
    exact ⟨⟨e, he⟩, by simp [v, pair, n]⟩
  obtain ⟨T, size, hit⟩ := Span.cover S v w all inj
  have sub : S ⊆ T.image Subtype.val ∪ T.image f := by
    intro e he
    obtain ⟨i, hi, nz⟩ := hit e he
    by_cases left : e = i.val
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨i, hi, left.symm⟩))
    by_cases right : e = f i
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨i, hi, right.symm⟩))
    exact (nz (by simp [v, pair, left, right])).elim
  calc
    _ ≤ (T.image Subtype.val ∪ T.image f).card := card_le_card sub
    _ ≤ (T.image Subtype.val).card + (T.image f).card := card_union_le _ _
    _ ≤ T.card + T.card := Nat.add_le_add card_image_le card_image_le
    _ ≤ 2 * Fintype.card δ := by omega

end EF.LP
end
