module
public import EF.Measure

@[expose] public section
noncomputable section
open Finset
namespace EF.Measure
universe u w
variable {τ : Type u} {ι : Type w} [Fintype τ]
variable {d : τ → ι → ℕ} {c h : τ → ℝ} {q : ι → ℕ} {b : ℝ} {x : τ → ℝ}
variable {a e r s : τ}

def transfer [DecidableEq τ] (x : τ → ℝ) (a e r s : τ) (l : ℝ) (t : τ) : ℝ :=
  x t - (if t = a then l else 0) - (if t = e then l else 0) +
    (if t = r then l else 0) + (if t = s then l else 0)

theorem avg_transfer [DecidableEq τ] (x f : τ → ℝ) (a e r s : τ) (l : ℝ) :
    avg (transfer x a e r s l) f =
      avg x f - l * (f a + f e) + l * (f r + f s) := by
  simp [avg,transfer,add_mul,sub_mul,ite_mul,sum_add_distrib,sum_sub_distrib]
  ring

theorem Fit.improve (fit : Fit d c q b x) (ne : a ≠ e)
    (pa : 0 < x a) (pe : 0 < x e)
    (eq : ∀ i, d r i + d s i = d a i + d e i)
    (cheap : c r + c s ≤ c a + c e) (drop : h r + h s < h a + h e) :
    ∃ y, Fit d c q b y ∧ avg y h < avg x h := by
  classical
  obtain ⟨nn,unit,means,price⟩ := fit
  let l := min (x a) (x e)
  have pos : 0 < l := lt_min pa pe
  let y := transfer x a e r s l
  have up (i : τ) (t : τ) : 0 ≤ if t = i then l else 0 := by
    split
    · exact pos.le
    exact le_rfl
  refine ⟨y,⟨?_,?_,?_,?_⟩,?_⟩
  · intro t
    apply add_nonneg _ (up s t)
    apply add_nonneg _ (up r t)
    by_cases ta : t = a
    · subst t
      simp [ne,l]
    by_cases te : t = e
    · subst t
      simp [ta,l]
    simp [ta,te,nn t]
  · have p := avg_transfer x (fun _ => 1) a e r s l
    rw [avg_const _ unit] at p
    simpa [avg,sub_add_cancel,y] using p
  · intro i
    unfold y
    rw [avg_transfer,means]
    have hq := congrArg (fun n : ℕ => (n : ℝ)) (eq i)
    simp only [Nat.cast_add] at hq
    rw [hq,sub_add_cancel]
  · unfold y
    rw [avg_transfer]
    linarith only [price,mul_le_mul_of_nonneg_left cheap pos.le]
  · unfold y
    rw [avg_transfer]
    linarith only [mul_lt_mul_of_pos_left drop pos]

end EF.Measure
end
