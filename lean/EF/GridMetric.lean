module
public import EF.GridBound

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset
universe u v
variable {ι : Type u} {α : Type v} [DecidableEq ι] [DecidableEq α]

def dist [Fintype ι] (x y : ι → ℤ) : ℝ :=
  ∑ i, |(x i : ℝ) - (y i : ℝ)|

def rate [Fintype ι] (c : (ι → ℤ) → ℝ) (x y : ι → ℤ) :=
  (c y - c x) / dist x y

/-- No slot of label i is lost when passing from A to B. -/
def keeps (g : α → ι) (i : ι) (A B : Finset α) := ∀ e, g e = i → e ∈ A → e ∈ B

variable {l x y : ι → ℤ} {g : α → ι} {A B C E : Finset α} {i : ι}

omit [DecidableEq α] in
theorem keeps.le (l : ι → ℤ) (h : keeps g i A B) : point l g A i ≤ point l g B i := by
  have sub : A.filter (fun e => g e = i) ⊆ B.filter (fun e => g e = i) := by
    intro e he
    obtain ⟨a,eq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h e eq a,eq⟩
  exact add_le_add_right (Int.ofNat_le.mpr (card_le_card sub)) _

theorem keeps.zero (h : keeps g i A B) : counts g (A \ B) i = 0 := by
  rw [counts,card_eq_zero,eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨ab,eq⟩ := mem_filter.mp he
  obtain ⟨a,b⟩ := mem_sdiff.mp ab
  exact b (h _ eq a)

omit [DecidableEq α] in
theorem no_slot (a : point l g A = x) (lo : x i = l i) (e : α) (eq : g e = i) :
    e ∉ A := by
  intro ea
  have pos : 0 < counts g A i := card_pos.mpr ⟨e,mem_filter.mpr ⟨ea,eq⟩⟩
  have val := (congrFun a i).trans lo
  unfold point at val
  omega

theorem oriented (a : point (floor x y) g A = x) (b : point (floor x y) g B = y)
    (left : C ⊆ A ∪ E) (right : E ⊆ C ∪ B) (i : ι) :
    (x i ≤ y i → keeps g i C E) ∧ (y i ≤ x i → keeps g i E C) := by
  constructor
  · intro xy e eq h
    exact (mem_union.mp (left h)).resolve_left (no_slot a (min_eq_left xy).symm e eq)
  intro yx e eq h
  exact (mem_union.mp (right h)).resolve_right (no_slot b (min_eq_right yx).symm e eq)

theorem diff (l : ι → ℤ) (g : α → ι) (A B : Finset α) (i : ι) :
    (point l g A i : ℝ) - (point l g B i : ℝ) =
      (counts g (A \ B) i : ℝ) - (counts g (B \ A) i : ℝ) := by
  have eq := Weight.cancel (fun e => if g e = i then (1 : ℝ) else 0) A B
  simp only [sum_boole] at eq
  simp only [point,Int.cast_add,Int.cast_natCast,add_sub_add_left_eq_sub,counts,eq]

variable [Fintype ι]

omit [DecidableEq α] in
theorem total (g : α → ι) (A : Finset α) : (∑ i, (counts g A i : ℝ)) = A.card := by
  simpa only [counts,sum_const,nsmul_eq_mul,mul_one] using
    sum_fiberwise A g (fun _ => (1 : ℝ))

theorem contraction (l : ι → ℤ) (g : α → ι) (A B : Finset α) :
    dist (point l g A) (point l g B) ≤ LP.Walk.len A B := by
  unfold LP.Walk.len LP.Walk.steps dist
  rw [Nat.cast_add,← total g,← total g,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [diff,abs_le]
  have n := Nat.cast_nonneg (α := ℝ) (counts g (A \ B) i)
  have m := Nat.cast_nonneg (α := ℝ) (counts g (B \ A) i)
  constructor <;> linarith

theorem isometric (l : ι → ℤ) (dir : ∀ i, keeps g i A B ∨ keeps g i B A) :
    dist (point l g A) (point l g B) = LP.Walk.len A B := by
  unfold LP.Walk.len LP.Walk.steps dist
  rw [Nat.cast_add,← total g,← total g,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [diff]
  rcases dir i with h|h
  · rw [h.zero,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),zero_add]
  rw [h.zero,Nat.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg _),add_zero]

end EF.Grid
end
