module
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Integer padding for the zero-sum selection

Clip each coordinate into the interval [−D, D] and repeat on the residual.
The same d new columns work for every coordinate, including an empty
coordinate type. The construction also covers d = 0 and D = 0.
-/

@[expose] public section
namespace EF
universe u
variable {δ : Type u}

/-- Split a vector of coordinate magnitudes at most dD into exactly d
integer vectors of coordinate magnitudes at most D. -/
theorem pad (z : δ → ℤ) (D d : ℕ) (bound : ∀ a, |z a| ≤ (d : ℤ)*D) :
    ∃ p : Fin d → δ → ℤ, (∀ i a, |p i a| ≤ (D : ℤ)) ∧ ∀ a, ∑ i, p i a = z a := by
  induction d generalizing z with
  | zero =>
    refine ⟨fun _ _ => 0, fun i => Fin.elim0 i, fun a => ?_⟩
    have h : z a = 0 := abs_nonpos_iff.mp (by simpa using bound a)
    simp [h]
  | succ d ih =>
    let y (a : δ) : ℤ := max (-(D : ℤ)) (min (D : ℤ) (z a))
    have hy (a : δ) : |y a| ≤ (D : ℤ) := by
      rw [abs_le]
      unfold y
      omega
    have rest (a : δ) : |z a - y a| ≤ (d : ℤ)*D := by
      have h := abs_le.mp (bound a)
      rw [Nat.cast_succ, Int.add_mul, Int.one_mul] at h
      have hn : (0 : ℤ) ≤ (d : ℤ)*D := Int.mul_nonneg (by omega) (by omega)
      rw [abs_le]
      unfold y
      omega
    obtain ⟨p,hp,hs⟩ := ih (fun a => z a - y a) rest
    refine ⟨Fin.cons (α := fun _ => δ → ℤ) y p, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hy
      | succ j => exact hp j
    · intro a
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hs]
      omega

end EF
end
