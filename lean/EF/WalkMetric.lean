module
public import EF.SharpLinear

@[expose] public section
noncomputable section
namespace EF.LP.Walk
open Finset
universe u
variable {α : Type u} [DecidableEq α] {A B C Z : Finset α}

def steps (A B : Finset α) := (A \ B).card + (B \ A).card

def len (A B : Finset α) : ℝ := steps A B

def Between (A C B : Finset α) : Prop := len A C + len C B = len A B

theorem length_symm (A B : Finset α) : len A B = len B A := by
  simp only [len,steps,add_comm]

theorem self (A : Finset α) : len A A = 0 := by simp [len,steps]

theorem positive (ab : A ≠ B) : 0 < len A B := by
  by_cases h : A ⊆ B
  · have out : ¬B ⊆ A := fun sub => ab (Subset.antisymm h sub)
    have p := card_pos.mpr (sdiff_nonempty.mpr out)
    exact Nat.cast_pos.mpr (show 0 < steps A B by unfold steps; omega)
  have p := card_pos.mpr (sdiff_nonempty.mpr h)
  exact Nat.cast_pos.mpr (show 0 < steps A B by unfold steps; omega)

theorem progress (h : Between A C B) (ac : A ≠ C) : steps C B < steps A B := by
  have pos := positive ac
  unfold Between at h
  have lt : len C B < len A B := by linarith
  exact Nat.cast_lt.mp lt

variable [Fintype α]

theorem formula (A B : Finset α) : len A B = ∑ e, |inc A e - inc B e| := by
  have entry (e) : |inc A e - inc B e| = inc (A \ B) e + inc (B \ A) e := by
    by_cases ea : e ∈ A <;> by_cases eb : e ∈ B <;> simp [inc,ea,eb]
  simp only [entry,sum_add_distrib,inc_sum,len,steps,Nat.cast_add]

theorem linear (A B : Finset α) :
    len A B = (A.card : ℝ) + ∑ e ∈ B, (1 - 2 * inc A e) := by
  have entry (e) : |inc A e - inc B e| = inc A e + inc B e * (1 - 2 * inc A e) := by
    by_cases ea : e ∈ A <;> by_cases eb : e ∈ B <;> norm_num [inc,ea,eb]
  rw [formula]
  simp only [entry,sum_add_distrib,inc_sum]
  simp [inc,ite_mul]

theorem tri (A C B : Finset α) : len A B ≤ len A C + len C B := by
  rw [formula,formula,formula,← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem between_iff : Between A C B ↔ A ∩ B ⊆ C ∧ C ⊆ A ∪ B := by
  unfold Between
  rw [formula,formula,formula,← sum_add_distrib]
  constructor
  · intro eq
    have tight (e : α) :
        |inc A e - inc C e| + |inc C e - inc B e| = |inc A e - inc B e| := by
      have h := (sum_eq_sum_iff_of_le (s := univ) (f := fun e => |inc A e - inc B e|)
        (g := fun e => |inc A e - inc C e| + |inc C e - inc B e|)
        (fun _ _ => abs_sub_le _ _ _)).mp eq.symm e (mem_univ e)
      exact h.symm
    constructor
    · intro e he
      obtain ⟨a,b⟩ := mem_inter.mp he
      by_contra c
      have h := tight e
      norm_num [inc,a,b,c] at h
    intro e c
    by_contra h
    have out := not_or.mp (mt mem_union.mpr h)
    have t := tight e
    norm_num [inc,out.1,out.2,c] at t
  rintro ⟨lo,hi⟩
  refine sum_congr rfl fun e _ => ?_
  have l : e ∈ A ∧ e ∈ B → e ∈ C := fun h => lo (mem_inter.mpr h)
  have u : e ∈ C → e ∈ A ∨ e ∈ B := fun h => mem_union.mp (hi h)
  by_cases a : e ∈ A <;> by_cases b : e ∈ B <;> by_cases c : e ∈ C <;>
    simp [a,b,c,inc] at *

theorem Between.left (h : Between A C B) (l : Between A Z C) : Between A Z B := by
  unfold Between at *
  linarith only [h,l,tri A Z B,tri Z C B]

theorem Between.right (h : Between A C B) (r : Between C Z B) : Between A Z B ∧ Between A C Z := by
  unfold Between at *
  constructor <;> linarith only [h,r,tri A Z B,tri A C Z]

end EF.LP.Walk
end
