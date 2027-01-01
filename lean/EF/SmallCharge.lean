module
public import EF.SmallRows

/-!
# Charges on actual labels and padding labels
A nonempty cell carries total charge one. Giving each padding label its
own full unit excludes it from every block of charge strictly below one.
-/
@[expose] public section
namespace EF.Small
open Finset
universe u v
variable {ι : Type u} {κ : Type v} {d : ℕ}

noncomputable def charge (f : ι → κ → ℕ) (d : ℕ) : Copy f d → ℝ :=
  spread f (fun i j ↦ 1 / (f i j : ℝ)) (fun _ : Fin d ↦ 1)

theorem charge_nonneg (f : ι → κ → ℕ) (d : ℕ) (x : Copy f d) :
    0 ≤ charge f d x := by
  rcases x with ⟨i, j, r⟩ | a
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  exact zero_le_one

theorem original_only (f : ι → κ → ℕ) (B : Finset (Copy f d))
    (light : (∑ x ∈ B, charge f d x) < 1) : ∀ a : Fin d, Sum.inr a ∉ B := by
  intro a h
  exact light.not_ge (single_le_sum (f := charge f d) (fun x _ ↦ charge_nonneg f d x) h)

variable [Fintype ι] [Fintype κ]

def active (f : ι → κ → ℕ) : ℕ := ∑ i, ∑ j, if f i j = 0 then 0 else 1

theorem active_le (f : ι → κ → ℕ) : active f ≤ Fintype.card ι * Fintype.card κ := by
  calc
    _ ≤ ∑ _i : ι, ∑ _j : κ, (1 : ℕ) :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by split <;> omega
    _ = _ := by simp

theorem charge_sum (f : ι → κ → ℕ) (d : ℕ) :
    (∑ x, charge f d x) = ((active f + d : ℕ) : ℝ) := by
  unfold charge active
  rw [sum_all, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add]
  congr 1
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul]
  by_cases h : f i j = 0
  · simp [h]
  rw [ite_eq_right h, Nat.cast_one, mul_one_div_cancel (Nat.cast_ne_zero.mpr h)]

theorem charge_selected (f : ι → κ → ℕ) (B : Finset (Copy f d))
    (pure : ∀ a : Fin d, Sum.inr a ∉ B) :
    (∑ i, ∑ j, (counts f B i j : ℝ) / (f i j : ℝ)) = ∑ x ∈ B, charge f d x := by
  have eq := sum_selected f B pure (charge f d) (fun i j ↦ 1 / (f i j : ℝ))
    (fun _ _ _ ↦ rfl)
  simpa only [nsmul_eq_mul, mul_one_div] using eq.symm

end EF.Small
end
