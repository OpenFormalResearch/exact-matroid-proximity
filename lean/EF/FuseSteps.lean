module
public import EF.Count

@[expose] public section
open Finset
namespace EF
universe u v w
variable {α : Type u} {Γ : Type v} {ι : Type w} [DecidableEq ι]
variable {d : Finset α → ι → ℕ} {C D : Finset α}
variable {x y z x' y' : ι → ℕ} {a b i j k : ι}

theorem Step.join (h : Step x y i j) (g : Step y z j k) : Step x z i k := by
  intro l
  have := h l
  have := g l
  omega

theorem Step.same (h : Step x y i i) : y = x := by
  funext k
  exact Nat.add_right_cancel (h k)

theorem Step.balance (h : Step x x' i j) (g : Step y y' j i) (k : ι) :
    x' k + y' k = x k + y k := by
  have hx := h k
  have hy := g k
  omega

theorem Step.away (h : Step x y i j) (ki : k ≠ i) (kj : k ≠ j) : y k = x k := by
  simpa [ki,kj] using h k

theorem Step.out (h : Step x y i j) (ne : i ≠ j) : y i + 1 = x i := by
  simpa [ne] using h i

theorem Step.incoming (h : Step x y i j) (ne : j ≠ i) : y j = x j + 1 := by
  simpa [ne] using h j

namespace Fusion

def toIndex (a b t : ι) : ι := if t = a then b else t

theorem fiber (ne : a ≠ b) (i : ι) : (toIndex a b i = b ↔ i = a ∨ i = b) := by
  by_cases h : i = a <;> simp [toIndex,h,ne]

@[simp] theorem to_left (a b : ι) : toIndex a b a = b := ite_eq_left rfl

@[simp] theorem to_right (a b : ι) : toIndex a b b = b := by simp [toIndex]

theorem outside (h : toIndex a b i ≠ b) : toIndex a b i = i := by
  have ia : i ≠ a := by rintro rfl; exact h (to_left _ _)
  exact ite_eq_right ia

theorem original (h : toIndex a b i ≠ b) (d : Finset α → ι → ℕ) (C : Finset α) :
    fuse d a b C (toIndex a b i) = d C i := by
  have ia : i ≠ a := by rintro rfl; exact h (to_left _ _)
  have ib : i ≠ b := by rintro rfl; exact h (to_right _ _)
  simp [outside h,fuse,ia,ib]

theorem lift_step (ne : a ≠ b) (h : Step (d C) (d D) i j) :
    Step (fuse d a b C) (fuse d a b D) (toIndex a b i) (toIndex a b j) := by
  intro k
  have ha := h a
  have hb := h b
  have hk := h k
  by_cases ka : k = a
  · subst k
    have skip (t : ι) : a ≠ toIndex a b t := by
      by_cases ta : t = a <;> simp [toIndex,ta,ne,Ne.symm]
    simp [fuse,skip]
  by_cases kb : k = b
  · subst k
    have e (t : ι) :
        (if b = toIndex a b t then 1 else 0 : ℕ) =
        (if a = t then 1 else 0) + (if b = t then 1 else 0) := by
      by_cases ta : t = a
      · subst t
        simp [ne.symm]
      simp [toIndex,ta,Ne.symm ta]
    simp [fuse,ne.symm,e]
    omega
  have e (t : ι) : (k = toIndex a b t) ↔ k = t := by
    by_cases ta : t = a <;> simp [toIndex,ta,ka,kb]
  simpa only [fuse,ite_eq_right ka,ite_eq_right kb,e] using hk

theorem lift_surplus (ne : a ≠ b) (h : fuse d a b D i < fuse d a b C i) :
    ∃ x, toIndex a b x = i ∧ d D x < d C x := by
  by_cases ia : i = a
  · simp [fuse,ia] at h
  by_cases ib : i = b
  · subst i
    simp [fuse,ne.symm] at h
    by_cases l : d D a < d C a
    · exact ⟨a,to_left _ _,l⟩
    exact ⟨b,to_right _ _,by omega⟩
  exact ⟨i,ite_eq_right ia,by simpa [fuse,ia,ib] using h⟩

end Fusion
end EF
