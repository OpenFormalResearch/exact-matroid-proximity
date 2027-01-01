module
public import EF.SteinSparse
public import EF.SteinBox
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# A descending construction of the Steinitz prefixes

For a set of k labels retain coefficients in [0,1] with weighted vector
sum zero and total mass at least k-d. To delete one label, rescale to
mass k-d-1 (if positive), then sparsify for the d coordinates and the
mass. At most d+1 fractional coefficients remain. If all coefficients
were positive, the total deficit d+1 would be strictly too large.
-/
@[expose] public section
namespace EF.Stein
open Finset
open scoped Classical
universe u v
variable {β : Type u} {δ : Type v} {s : Finset β} {w : β → ℚ}

/-- The total deficit equals d+1 but each strictly fractional item can
supply less than one unit of deficit. -/
theorem has_zero {d : ℕ} (box : Box s w) (sparse : (frac s w).card ≤ d+1)
    (total : ∑ x ∈ s, w x = (s.card:ℚ)-d-1) : ∃ x ∈ s, w x = 0 := by
  by_contra none
  have pos (x : β) (hx : x ∈ s) : 0 < w x :=
    lt_of_le_of_ne (box x hx).1 fun e ↦ none ⟨x,hx,e.symm⟩
  have eq : ∑ x ∈ frac s w, (1-w x) = (d:ℚ)+1 := by
    have outside (x : β) (hx : x ∈ s) (hn : x ∉ frac s w) : 1-w x = 0 := by
      have full : 1 ≤ w x := le_of_not_gt fun lt ↦ hn (mem_filter.mpr ⟨hx,pos x hx,lt⟩)
      exact sub_eq_zero.mpr (le_antisymm full (box x hx).2)
    rw [sum_subset (show frac s w ⊆ s from filter_subset _ _) outside,
      sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,total]
    ring
  have ne : (frac s w).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at eq
    linarith only [eq,Nat.cast_nonneg (α := ℚ) d]
  obtain ⟨i,hi⟩ := ne
  have lt : ∑ x ∈ frac s w, (1-w x) < ∑ _ ∈ frac s w, (1:ℚ) := by
    refine sum_lt_sum (fun x hx ↦ sub_le_self _ (mem_filter.mp hx).2.1.le)
      ⟨i,hi,sub_lt_self _ (mem_filter.mp hi).2.1⟩
  rw [eq,sum_const,nsmul_eq_mul,mul_one] at lt
  exact lt.not_ge (by exact_mod_cast sparse)

variable [Fintype δ] {v : β → δ → ℚ}

def Balanced (v : β → δ → ℚ) (s : Finset β) : Prop :=
  ∃ w : β → ℚ, Box s w ∧ (s.card:ℚ)-Fintype.card δ ≤ ∑ x ∈ s, w x ∧
    ∀ a, ∑ x ∈ s, w x * v x a = 0

theorem balanced_of_zero (v : β → δ → ℚ) (s : Finset β)
    (hz : ∀ a, ∑ x ∈ s, v x a = 0) : Balanced v s := by
  refine ⟨fun _ ↦ 1,fun _ _ ↦ ⟨zero_le_one,le_rfl⟩,?_,fun a ↦ ?_⟩
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact sub_le_self _ (Nat.cast_nonneg _)
  simpa only [one_mul] using hz a

theorem balanced_small (v : β → δ → ℚ) (s : Finset β) (le : s.card ≤ Fintype.card δ) :
    Balanced v s := by
  refine ⟨fun _ ↦ 0,fun _ _ ↦ ⟨le_rfl,zero_le_one⟩,?_,fun _ ↦ by simp⟩
  rw [sum_const_zero]
  exact sub_nonpos.mpr (Nat.cast_le.mpr le)

/-- Delete a label while preserving the deficit bound. -/
theorem delete_one (ok : Balanced v s) (ne : s.Nonempty) : ∃ i ∈ s, Balanced v (s.erase i) := by
  by_cases small : s.card ≤ Fintype.card δ + 1
  · obtain ⟨i,hi⟩ := ne
    exact ⟨i,hi,balanced_small v _ (by rw [card_erase_of_mem hi]; omega)⟩
  obtain ⟨w,box,mass,hz⟩ := ok
  let r : ℚ := (s.card:ℚ)-Fintype.card δ-1
  have rp : 0 < r := by
    have lt : (Fintype.card δ:ℚ) + 1 < s.card := by exact_mod_cast (lt_of_not_ge small)
    unfold r
    linarith only [lt]
  have rm : r ≤ ∑ x ∈ s, w x := by unfold r; linarith only [mass]
  have mp := rp.trans_le rm
  let t := r / ∑ x ∈ s, w x
  have tp : 0 < t := div_pos rp mp
  have tl : t ≤ 1 := (div_le_one₀ mp).mpr rm
  have b : Box s (fun x ↦ t*w x) := fun x hx ↦
    ⟨mul_nonneg tp.le (box x hx).1,(mul_le_of_le_one_left (box x hx).1 tl).trans (box x hx).2⟩
  let aug : β → Option δ → ℚ := fun x a ↦ Option.elim a 1 (v x)
  obtain ⟨u,bu,sparse,keep⟩ := thin aug s _ b
  rw [Fintype.card_option] at sparse
  have eu : ∑ x ∈ s, u x = r := by
    have e := keep none
    change ∑ x ∈ s, u x * 1 = ∑ x ∈ s, t*w x * 1 at e
    simp only [mul_one] at e
    rw [e,← mul_sum]
    exact div_mul_cancel₀ _ mp.ne'
  have hu (a : δ) : ∑ x ∈ s, u x * v x a = 0 := by
    have e := keep (some a)
    change ∑ x ∈ s, u x * v x a = ∑ x ∈ s, t*w x * v x a at e
    rw [e]
    simp only [mul_assoc,← mul_sum,hz,mul_zero]
  obtain ⟨i,hi,ui⟩ := has_zero bu sparse eu
  refine ⟨i,hi,u,fun x hx ↦ bu x (mem_erase.mp hx).2,?_,fun a ↦ ?_⟩
  · rw [sum_erase _ ui,eu]
    have e : ((s.erase i).card:ℚ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
    unfold r
    linarith only [e]
  rw [sum_erase_eq_sub hi,hu,ui,zero_mul,sub_zero]

/-- Recursive deletion realizes the bounded sets in one nested chain. -/
theorem chain (s : Finset β) (ok : Balanced v s) :
    ∃ P : ℕ → Finset β, Prefixes s P ∧ ∀ k, Balanced v (P k) := by
  by_cases ne : s.Nonempty
  · obtain ⟨i,hi,next⟩ := delete_one ok ne
    obtain ⟨P,h,b⟩ := chain (s.erase i) next
    let R : ℕ → Finset β := fun k ↦ if k < s.card then P k else s
    have sub (k : ℕ) : R k ⊆ s := by
      unfold R
      split
      · exact (h.sub k).trans (erase_subset _ _)
      exact Subset.rfl
    refine ⟨R,⟨sub,?_,?_⟩,?_⟩
    · intro k le
      unfold R
      split
      · exact h.card k (by rw [card_erase_of_mem hi]; omega)
      omega
    · intro k l le
      by_cases lt : l < s.card
      · simp only [R,ite_eq_left lt,ite_eq_left (le.trans_lt lt)]
        exact h.mono k l le
      rw [show R l = s from ite_eq_right lt]
      exact sub k
    intro k
    unfold R
    split
    · exact b k
    exact ok
  refine ⟨fun _ ↦ s,⟨fun _ ↦ Subset.rfl,?_,fun _ _ _ ↦ Subset.rfl⟩,fun _ ↦ ok⟩
  intro k le
  have sc : s.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
  omega
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

/-- The unweighted sum is the sum of the missing fractions. -/
theorem norm_le (ok : Balanced v s) {D : ℚ} (dp : 0 ≤ D)
    (bd : ∀ x ∈ s, ∀ a, |v x a| ≤ D) (a : δ) :
    |∑ x ∈ s, v x a| ≤ (Fintype.card δ:ℚ) * D := by
  obtain ⟨w,box,mass,hz⟩ := ok
  have eq : ∑ x ∈ s, (1-w x)*v x a = ∑ x ∈ s, v x a := by
    simp only [sub_mul,one_mul,sum_sub_distrib,hz,sub_zero]
  rw [← eq]
  calc
    _ ≤ ∑ x ∈ s, |(1-w x)*v x a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ s, (1-w x)*D := by
      refine sum_le_sum fun x hx ↦ ?_
      have nn := sub_nonneg.mpr (box x hx).2
      rw [abs_mul,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (bd x hx a) nn
    _ ≤ _ := by
      rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith only [mass]) dp

theorem rational_prefixes (v : β → δ → ℚ) (s : Finset β) {D : ℚ} (dp : 0 ≤ D)
    (bd : ∀ x ∈ s, ∀ a, |v x a| ≤ D) (zero : ∀ a, ∑ x ∈ s, v x a = 0) :
    ∃ P : ℕ → Finset β, Prefixes s P ∧
      ∀ k a, |∑ x ∈ P k, v x a| ≤ (Fintype.card δ:ℚ) * D := by
  obtain ⟨P,h,b⟩ := chain s (balanced_of_zero v s zero)
  exact ⟨P,h,fun k a ↦ norm_le (b k) dp (fun x hx ↦ bd x (h.sub k hx)) a⟩

end EF.Stein
end
