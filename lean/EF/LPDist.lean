module
public import EF.LPDistMarginal

/-! The exact marginal equations transfer an L¹ estimate to every
bounded weight coordinate, without any dimension or vertex hypothesis. -/
@[expose] public section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {𝓑 : Finset (Finset α)}
  {p : ↥𝓑 → ℝ} {δ : Type v} {w : α → δ → ℤ} {b : δ → ℝ}

namespace Distance

theorem weight (w : α → δ → ℤ) (C : Finset α) (a : δ) :
    wt w C a = ∑ e, inc C e * (w e a : ℝ) := by
  simp [wt,inc,ite_mul]

theorem moment (h : Feas (col 𝓑 w) b p) (a : δ) :
    (∑ e, marginal p e * (w e a : ℝ)) = b a := by
  rw [← h.2 a]
  simp only [marginal,avg,col,weight,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem error (h : Feas (col 𝓑 w) b p) (A : ↥𝓑) (Δ : ℕ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) (a : δ) :
    |wt w A.val a - b a| ≤ (∑ e, |marginal p e - inc A.val e|) * (Δ : ℝ) := by
  rw [abs_sub_comm,weight,← moment h a,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bd e a) (abs_nonneg _)

end Distance

theorem limits (h : Feas (col 𝓑 w) b p) (A : ↥𝓑) (ha : 0 < p A)
    (S : Finset α) (cover : ∀ e, varies p e → e ∈ S)
    (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) :
    (∑ e, |marginal p e - inc A.val e|) ≤ (S.card : ℝ) ∧
      ∀ a, |wt w A.val a - b a| ≤ (S.card : ℝ) * (Δ : ℝ) := by
  have le := Distance.distance h.1 ha S cover
  exact ⟨le,fun a ↦ (Distance.error h A Δ bd a).trans
    (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))⟩

end EF.LP
