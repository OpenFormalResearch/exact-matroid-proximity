module
public import EF.Count

/-! A projected exchange between two terms of an average preserves all
totals. If they straddle one target, the sum of positive excesses drops.
At the return coordinate the weaker strict order suffices. -/
@[expose] public section
namespace EF.Jensen
open Finset
universe u v w z
variable {α : Type u} {Γ : Type v} {ι : Type w} {β : Type z}

section Sites
variable [Fintype β] {f : β → ℕ} {q : ℕ}

/-- A nonconstant integer sample with prescribed mean has entries on
both sides of the mean. -/
theorem sides (mean : ∑ t, f t = Fintype.card β * q) {t : β} (ne : f t ≠ q) :
    ∃ a b, q < f a ∧ f b < q := by
  have eq : ∑ t, f t = ∑ _ : β, q := by simpa using mean
  have high : ∃ a, q < f a := by
    by_contra none
    have le (i) : f i ≤ q := le_of_not_gt fun h ↦ none ⟨i,h⟩
    exact (sum_lt_sum (fun i _ ↦ le i) ⟨t,mem_univ _,lt_of_le_of_ne (le t) ne⟩).ne eq
  have low : ∃ b, f b < q := by
    by_contra none
    have le (i) : q ≤ f i := le_of_not_gt fun h ↦ none ⟨i,h⟩
    exact (sum_lt_sum (fun i _ ↦ le i) ⟨t,mem_univ _,lt_of_le_of_ne (le t) ne.symm⟩).ne eq.symm
  obtain ⟨a,ha⟩ := high
  obtain ⟨b,hb⟩ := low
  exact ⟨a,b,ha,hb⟩

variable [DecidableEq β]

def swap (C : β → α) (a b : β) (X Y : α) (t : β) : α :=
  if t = a then X else if t = b then Y else C t

private theorem split [AddCommMonoid Γ] (g : β → Γ) {a b : β} (ab : a ≠ b) :
    ∑ t, g t = g a + g b + ∑ t ∈ (univ.erase a).erase b, g t := by
  have mb : b ∈ (univ : Finset β).erase a := mem_erase.mpr ⟨ab.symm,mem_univ _⟩
  rw [add_assoc,add_sum_erase _ _ mb,add_sum_erase _ _ (mem_univ a)]

theorem pairSums [AddCommMonoid Γ] (g : α → Γ) (C : β → α) {a b : β} (ab : a ≠ b)
    (X Y : α) : ∃ r : Γ, (∑ t, g (C t)) = g (C a) + g (C b) + r ∧
      (∑ t, g (swap C a b X Y t)) = g X + g Y + r := by
  refine ⟨_,split (fun t ↦ g (C t)) ab,?_⟩
  rw [split (fun t ↦ g (swap C a b X Y t)) ab]
  have atA : swap C a b X Y a = X := by simp [swap]
  have atB : swap C a b X Y b = Y := by simp [swap,ab.symm]
  rw [atA,atB]
  congr 1
  refine sum_congr rfl fun t ht ↦ ?_
  obtain ⟨tb,ta⟩ := mem_erase.mp ht
  rw [swap,ite_eq_right (mem_erase.mp ta).1,ite_eq_right tb]

end Sites

variable {c d c' d' : ι → ℕ} {i j : ι}

def excess [Fintype ι] (q c : ι → ℕ) := ∑ i, (c i - q i)

variable [DecidableEq ι]

theorem conserved (fc : Step c c' i j) (fd : Step d d' j i) (k : ι) :
    c' k + d' k = c k + d k := by
  have a := fc k
  have b := fd k
  omega

theorem drop [Fintype ι] (q : ι → ℕ) (hi : q i < c i) (lo : d i < q i) (back : c j < d j)
    (fc : Step c c' i j) (fd : Step d d' j i) :
    excess q c' + excess q d' < excess q c + excess q d := by
  have ij : i ≠ j := by rintro rfl; omega
  unfold excess
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_lt_sum ?_ ⟨i,mem_univ _,?_⟩
  · intro k _
    have a := fc k
    have b := fd k
    by_cases ki : k = i
    · subst k
      simp [ij] at a b
      omega
    by_cases kj : k = j
    · subst k
      simp [ij.symm] at a b
      omega
    simp only [ite_eq_right ki,ite_eq_right kj] at a b
    omega
  have a := fc i
  have b := fd i
  simp [ij] at a b
  omega

end EF.Jensen
