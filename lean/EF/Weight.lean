module
public import EF.WeightParts

/-! The full flow represents the difference of the two weight vectors.
Any positive zero-sum subflow realized by a family member witnesses
strict progress without changing the target weight. -/
@[expose] public section
namespace EF
open Finset
universe u v w z
variable {α : Type u} [DecidableEq α] {δ : Type v} {ι : Type w} {κ : Type z}
  [Fintype ι] [Fintype κ] {A B D : Finset α} {X : ι → Finset α} {Y : κ → Finset α}
  {W : α → δ → ℤ} {u : ι → δ → ℤ} {v : κ → δ → ℤ} {f l : ι → κ → ℕ}

theorem weightDiff (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (wx : ∀ i, ∀ e ∈ X i, W e = u i) (wy : ∀ j, ∀ e ∈ Y j, W e = v j)
    (rows : ∀ i, ∑ j, f i j = (X i).card) (cols : ∀ j, ∑ i, f i j = (Y j).card) (a : δ) :
    (∑ i, ∑ j, (f i j : ℤ) * (u i a - v j a)) =
      (∑ e ∈ A, W e a) - (∑ e ∈ B, W e a) := by
  have row := Weight.partition px (fun e ↦ W e a) (fun i ↦ u i a)
    (fun i e he ↦ congrFun (wx i e he) a)
  have col := Weight.partition py (fun e ↦ W e a) (fun j ↦ v j a)
    (fun j e he ↦ congrFun (wy j e he) a)
  have m := Weight.matrix f (fun i ↦ u i a) (fun j ↦ v j a)
  simp only [rows,cols] at m
  rw [← row,← col,Weight.cancel] at m
  simpa only [nsmul_eq_mul] using m

theorem weightCloser (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (wx : ∀ i, ∀ e ∈ X i, W e = u i) (wy : ∀ j, ∀ e ∈ Y j, W e = v j)
    (lo : A ∩ B ⊆ D) (hi : D ⊆ A ∪ B)
    (rowD : ∀ i, (D ∩ X i).card = ∑ j, l i j)
    (colD : ∀ j, (Y j \ D).card = ∑ i, l i j)
    (nonempty : 0 < ∑ i, ∑ j, l i j)
    (zero : ∀ a, ∑ i, ∑ j, (l i j : ℤ) * (u i a - v j a) = 0) :
    (∀ a, (∑ e ∈ D, W e a) = ∑ e ∈ B, W e a) ∧ (A \ D).card < (A \ B).card := by
  refine ⟨fun a ↦ ?_,?_⟩
  · have diff := weightDiff (f := l) (u := u) (v := v) (W := W)
      (Weight.added px hi) (Weight.dropped py lo)
      (fun i e h ↦ wx i e (mem_inter.mp h).2)
      (fun j e h ↦ wy j e (mem_sdiff.mp h).1)
      (fun i ↦ (rowD i).symm) (fun j ↦ (colD j).symm) a
    exact sub_eq_zero.mp (diff.symm.trans (zero a))
  have exact_distance := Weight.progress px lo hi rowD
  omega

end EF
