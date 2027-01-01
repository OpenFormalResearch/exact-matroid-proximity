module
public import EF.GridDecompose

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
universe u v
variable {ι : Type u} [Fintype ι] {σ : Type v} [Fintype σ]
variable {x : ι → ℝ} {y : σ → ι → ℝ} {a : σ → ℝ} {z : σ → ι → ℤ} {R : ℝ}

theorem avg_plane (ha : Prob a) (fit : ∀ i, avg a (fun j => y j i) = x i) :
    avg a (fun j => plane x (y j)) = spread x := by
  rw [← plane_self]
  simp only [avg,plane,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let f := Int.fract (x i)
  let n : ℝ := ⌊x i⌋
  calc
    _ = ∑ j, (a j*f + (1-2*f)*(a j*y j i - a j*n)) := by
      refine sum_congr rfl fun j _ => ?_
      unfold f n
      ring
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,← sum_mul,ha.2,one_mul,one_mul]
      rw [show (∑ j, a j * y j i) = x i from fit i]

theorem avg_bound (ha : Prob a) (fit : ∀ i, avg a (fun j => y j i) = x i)
    (box : ∀ j, Box x (y j)) (near : ∀ j, err (y j) (z j) ≤ R) :
    avg a (fun j => err x (z j)) ≤ R + spread x := by
  have all (j) : err x (z j) ≤ R + plane x (y j) :=
    (triangle x (y j) (z j)).trans ((add_le_add (box j).major (near j)).trans_eq (add_comm _ _))
  calc
    _ ≤ avg a (fun j => R + plane x (y j)) :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (all j) (ha.1 j))
    _ = avg a (fun _ => R) + avg a (fun j => plane x (y j)) := by
      simp only [avg,mul_add,sum_add_distrib]
    _ = _ := by rw [avg_const _ ha.2,avg_plane ha fit]

theorem mean_bound (ha : Prob a) (fit : ∀ i, avg a (fun j => y j i) = x i)
    (near : ∀ j, err (y j) (z j) ≤ R) :
    (∑ i, |x i - avg a (fun j => (z j i : ℝ))|) ≤ R := by
  have upper : avg a (fun j => err (y j) (z j)) ≤ R := by
    refine le_trans ?_ (avg_const _ ha.2 R).le
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (near j) (ha.1 j))
  apply le_trans _ upper
  simp only [avg,err,mul_sum]
  rw [sum_comm (s := (univ : Finset σ))]
  refine sum_le_sum fun i _ => ?_
  rw [← fit i,avg,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (ha.1 j)]

end EF.Grid
end
