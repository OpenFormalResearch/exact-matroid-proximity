module
-- Reuse the same generated equation and congruence proofs across branches.
public import EF.LPZeroMove
public import EF.LPDefs
public import EF.Rank
@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} {δ : Type v}
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

theorem Prob.witness (hp : Prob p) : ∃ C, 0 < p C := by
  by_contra! h
  have u : ∑ C, p C ≤ 0 := sum_nonpos (fun C _ => h C)
  rw [hp.2] at u
  exact one_pos.not_ge u

theorem weight_eq (A : Finset α) (a : δ) : wt w A a = (↑(∑ e ∈ A, w e a) : ℝ) := by
  simp [wt]

variable [Fintype δ]
def toll (w : α → δ → ℤ) (t : δ → ℝ) (e : α) : ℝ := ∑ a, t a * (w e a : ℝ)

theorem toll_eq (t : δ → ℝ) (A : Finset α) :
    (∑ e ∈ A, toll w t e) = ∑ a, t a * wt w A a := by
  simp only [toll, wt, mul_sum]
  exact sum_comm

theorem same_toll (t : δ → ℝ) {A B : Finset α} {s : δ → ℤ}
    (ha : ∀ a, (∑ e ∈ A, w e a) = s a) (hb : ∀ a, (∑ e ∈ B, w e a) = s a) :
    (∑ e ∈ A, toll w t e) = ∑ e ∈ B, toll w t e := by
  simp only [toll_eq,weight_eq,ha,hb]

variable [Fintype α] [DecidableEq α]
theorem inc_sum (A : Finset α) : (∑ e, inc A e) = (A.card : ℝ) := by
  simp [inc]

theorem inc_dist (A B : Finset α) (same : A.card = B.card) :
    (∑ e, |inc A e - inc B e|) = 2 * ((A \ B).card : ℝ) := by
  have row (e : α) : |inc A e - inc B e| = 2 * inc (A \ B) e + inc B e - inc A e := by
    by_cases h : e ∈ A <;> by_cases g : e ∈ B <;> norm_num [inc,h,g]
  simp only [row,sum_sub_distrib,sum_add_distrib,← mul_sum,inc_sum,same,add_sub_cancel_right]

theorem dist_bound (x : α → ℝ) (A B : Finset α) (same : A.card = B.card) :
    (∑ e, |x e - inc B e|) ≤ (∑ e, |x e - inc A e|) + 2 * ((A \ B).card : ℝ) := by
  rw [← inc_dist A B same,← sum_add_distrib]
  exact sum_le_sum (fun e _ => abs_sub_le (x e) (inc A e) (inc B e))

end EF.LP
