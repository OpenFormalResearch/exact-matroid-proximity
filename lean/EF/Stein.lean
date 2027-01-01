module
public import EF.SteinOrder

/-!
# Steinitz rearrangement and short integer zero sums

An arbitrary finite zero-sum collection of labelled integer vectors in
[-D,D]^d has a nested family of prefixes with all sums in [-dD,dD]^d.
Consequently a minimal nonempty zero sum has at most (2dD+1)^d terms.
-/
@[expose] public section
namespace EF
open Finset
open scoped Classical
universe u v
variable {β : Type u} {δ : Type v} [Fintype δ]

/-- Steinitz's bound for the sup norm, in nested-prefix form. -/
theorem steinitz (v : β → δ → ℤ) (D : ℕ) (s : Finset β)
    (bd : ∀ x ∈ s, ∀ a, |v x a| ≤ (D:ℤ)) (zero : ∀ a, ∑ x ∈ s, v x a = 0) :
    ∃ P : ℕ → Finset β, Stein.Prefixes s P ∧
      ∀ k a, |∑ x ∈ P k, v x a| ≤ ((Fintype.card δ*D:ℕ):ℤ) := by
  let w : β → δ → ℚ := fun x a ↦ v x a
  have qbd (x : β) (hx : x ∈ s) (a : δ) : |w x a| ≤ (D:ℚ) := by
    unfold w
    exact_mod_cast bd x hx a
  have qzero (a : δ) : ∑ x ∈ s, w x a = 0 := by
    unfold w
    exact_mod_cast zero a
  obtain ⟨P,h,b⟩ := Stein.rational_prefixes w s (Nat.cast_nonneg D) qbd qzero
  refine ⟨P,h,fun k a ↦ ?_⟩
  have le := b k a
  unfold w at le
  exact_mod_cast le

/-- A short nonempty zero sum, with no assumptions on the label type. -/
theorem shortZero (v : β → δ → ℤ) (D : ℕ) (s : Finset β)
    (bd : ∀ x ∈ s, ∀ a, |v x a| ≤ (D:ℤ)) (ne : s.Nonempty)
    (zero : ∀ a, ∑ x ∈ s, v x a = 0) :
    ∃ B ⊆ s, B.Nonempty ∧ (∀ a, ∑ x ∈ B, v x a = 0) ∧
      B.card ≤ (2*Fintype.card δ*D+1)^Fintype.card δ := by
  obtain ⟨P,h,b⟩ := steinitz v D s bd zero
  rw [Nat.mul_assoc 2 (Fintype.card δ) D]
  exact Stein.short_of_prefixes v (Fintype.card δ*D) h b ne zero

/-- The bound on the length of any inclusion-minimal zero-sum block. -/
theorem minimalZeroLength (v : β → δ → ℤ) (D : ℕ) (s : Finset β)
    (bd : ∀ x ∈ s, ∀ a, |v x a| ≤ (D:ℤ)) (ne : s.Nonempty)
    (zero : ∀ a, ∑ x ∈ s, v x a = 0)
    (minimal : ∀ B ⊆ s, B.Nonempty → (∀ a, ∑ x ∈ B, v x a = 0) → B = s) :
    s.card ≤ (2*Fintype.card δ*D+1)^Fintype.card δ := by
  obtain ⟨B,bs,bn,bz,len⟩ := shortZero v D s bd ne zero
  exact (minimal B bs bn bz) ▸ len

end EF
end
