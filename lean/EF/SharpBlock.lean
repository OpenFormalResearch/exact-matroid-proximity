module
public import EF.Small
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset
open scoped Classical
namespace EF.Small
universe u v w
variable {ι : Type u} {κ : Type v} {δ : Type w} {f : ι → κ → ℕ} {d : ℕ}

def genuine (T : Finset (Copy f d)) : Prop :=
  ∃ (i : ι) (j : κ) (r : Fin (f i j)), Sum.inl ⟨i,j,r⟩ ∈ T

theorem genuine_univ [Fintype ι] [Fintype κ] (d : ℕ) (pos : 0 < ∑ i, ∑ j, f i j) :
    genuine (univ : Finset (Copy f d)) := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  exact ⟨i,j,⟨0,Nat.pos_of_ne_zero hj⟩,mem_univ _⟩

/-- A block containing both a genuine and a padding label costs strictly
more than one, even if the charge on its genuine label is tiny. -/
theorem mixed {T : Finset (Copy f d)} (g : genuine T)
    {a : Fin d} (pad : Sum.inr a ∈ T) : 1 < ∑ x ∈ T, charge f d x := by
  obtain ⟨i,j,r,h⟩ := g
  have pos : 0 < charge f d (.inl ⟨i,j,r⟩) :=
    div_pos one_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt r.isLt))
  have ne : Sum.inl ⟨i,j,r⟩ ∈ T.erase (Sum.inr a) := mem_erase.mpr ⟨by simp,h⟩
  have sum := pos.trans_le (single_le_sum (fun x _ => charge_nonneg f d x) ne)
  rw [← sum_erase_add T (charge f d) pad]
  exact lt_add_of_pos_left _ sum

theorem charge_length (v : Copy f d → δ → ℤ) (L : ℕ)
    (extract : ∀ s : Finset (Copy f d), s.Nonempty → (∀ a, ∑ x ∈ s, v x a = 0) →
      ∃ T ⊆ s, T.Nonempty ∧ (∀ a, ∑ x ∈ T, v x a = 0) ∧ T.card ≤ L)
    (heavy : ∀ T : Finset (Copy f d), T.Nonempty → (∀ a, ∑ x ∈ T, v x a = 0) →
      T.card ≤ L → (∀ a : Fin d, Sum.inr a ∉ T) → 1 < ∑ x ∈ T, charge f d x)
    (s : Finset (Copy f d)) (zero : ∀ a, ∑ x ∈ s, v x a = 0) :
    ∃ k : ℕ, s.card ≤ L * k ∧ (k : ℝ) ≤ ∑ x ∈ s, charge f d x ∧
      (genuine s → (k : ℝ) < ∑ x ∈ s, charge f d x) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨T,sub,pos,z,size⟩ := extract s ne zero
      have cost : (1 : ℝ) ≤ ∑ x ∈ T, charge f d x := by
        by_contra! cheap
        exact cheap.not_ge (heavy T pos z size (original_only f T cheap)).le
      have strict (g : genuine T) : (1 : ℝ) < ∑ x ∈ T, charge f d x := by
        by_cases pure : ∀ a : Fin d, Sum.inr a ∉ T
        · exact heavy T pos z size pure
        obtain ⟨a,h⟩ := not_forall.mp pure
        exact mixed g (not_not.mp h)
      have rest (a) : ∑ x ∈ s \ T, v x a = 0 := by
        have eq := sum_sdiff (f := fun x => v x a) sub
        rwa [z,add_zero,zero] at eq
      obtain ⟨k,hk,weak,strong⟩ := ih (s \ T) (sdiff_ssubset sub pos) rest
      refine ⟨k+1,?_,?_,?_⟩
      · rw [Nat.mul_succ,← card_sdiff_add_card_eq_card sub]
        exact Nat.add_le_add hk size
      · rw [Nat.cast_add,Nat.cast_one,← sum_sdiff (f := charge f d) sub]
        exact add_le_add weak cost
      · rintro ⟨i,j,r,h⟩
        rw [Nat.cast_add,Nat.cast_one,← sum_sdiff (f := charge f d) sub]
        by_cases ht : Sum.inl ⟨i,j,r⟩ ∈ T
        · exact add_lt_add_of_le_of_lt weak (strict ⟨i,j,r,ht⟩)
        exact add_lt_add_of_lt_of_le (strong ⟨i,j,r,mem_sdiff.mpr ⟨h,ht⟩⟩) cost
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨0,by simp,by simp,by simp [genuine]⟩

end EF.Small
