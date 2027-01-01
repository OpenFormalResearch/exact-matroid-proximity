module
public import FC7Geometry

/-!
The segment between two indicators contains no third indicator.
A small multiple of any modular quote preserves all strict comparisons
against a fixed incumbent over a finite family.
-/

@[expose] public section
noncomputable section
namespace FC7
open Finset EF EF.LP
universe u
variable {α : Type u} [DecidableEq α] {A B C : Finset α}

theorem binary_left {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : a • inc A + b • inc B = inc C) : C = A := by
  ext e
  have eq := congrFun h e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at eq
  by_cases hc : e ∈ C <;> by_cases he : e ∈ A
  · exact iff_of_true hc he
  · exfalso
    by_cases h' : e ∈ B <;> simp [inc,hc,he,h'] at eq
    linarith
  · exfalso
    by_cases h' : e ∈ B <;> simp [inc,hc,he,h'] at eq <;> linarith
  · exact iff_of_false hc he

theorem binary_segment (h : inc C ∈ segment ℝ (inc A) (inc B)) : C = A ∨ C = B := by
  obtain ⟨a,b,ha,hb,hab,eq⟩ := h
  rcases ha.eq_or_lt with z|p
  · exact Or.inr (binary_left (show 0 < b by linarith) ha ((add_comm _ _).trans hab)
      ((add_comm _ _).trans eq))
  · exact Or.inl (binary_left p hb hab eq)

theorem indicator_price [Fintype α] (t : α → ℝ) (C : Finset α) :
    (∑ e, t e * inc C e) = ∑ e ∈ C, t e := by
  simp [inc,mul_ite]

/-- The incumbent need not be the unique minimizer, or even optimal.
The implication is required only for its strictly more expensive rivals. -/
theorem perturb {F : Finset (Finset α)} {c : Finset α → ℝ} (v : Valued F c)
    (ha : A ∈ F) (t : α → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ Valued F (fun U => c U + ε * ∑ e ∈ U, t e) ∧
      ∀ C ∈ F, c A < c C → c A + ε * (∑ e ∈ A, t e) < c C + ε * ∑ e ∈ C, t e := by
  let T := fun U : Finset α => ∑ e ∈ U, t e
  let gap := fun U => if c A < c U ∧ T U < T A then (c U - c A) / (T A - T U) else 1
  obtain ⟨D,_,lo⟩ := exists_min_image F gap ⟨A,ha⟩
  have pos : 0 < gap D := by
    unfold gap
    split
    · rename_i h
      exact div_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
    · exact zero_lt_one
  let ε := gap D / 2
  have he : 0 < ε := half_pos pos
  refine ⟨ε,he,?_,?_⟩
  · simpa only [mul_sum] using v.price (fun e => ε * t e)
  intro C hc h
  change c A + ε * T A < c C + ε * T C
  rcases lt_or_ge (T C) (T A) with less|more
  · have small : ε < gap C := (half_lt_self pos).trans_le (lo C hc)
    rw [show gap C = (c C - c A) / (T A - T C) from ite_eq_left ⟨h,less⟩] at small
    linarith only [(lt_div_iff₀ (sub_pos.mpr less)).mp small]
  exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left more he.le)

end FC7
end
