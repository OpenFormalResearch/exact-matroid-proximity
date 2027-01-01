module
public import EF.Transfer
public import EF.Jensen

@[expose] public section
noncomputable section
open Finset
namespace EF.Measure
universe u w
variable {τ : Type u} {ι : Type w} [Fintype τ]
variable {d : τ → ι → ℕ} {c : τ → ℝ} {q : ι → ℕ} {b : ℝ} {x : τ → ℝ}

theorem opposite {f g : τ → ℝ} {z : τ} (eq : ∑ t, f t = ∑ t, g t)
    (ne : f z ≠ g z) : ∃ t, f t < g t := by
  by_contra no
  have le (t : τ) : g t ≤ f t := le_of_not_gt fun h => no ⟨t,h⟩
  have lt := sum_lt_sum (s := univ) (fun t _ => le t)
    ⟨z,mem_univ _,lt_of_le_of_ne (le z) ne.symm⟩
  exact lt.ne eq.symm

theorem Fit.sides (fit : Fit d c q b x) {i : ι} {t : τ} (pos : 0 < x t)
    (ne : d t i ≠ q i) :
    ∃ a e, 0 < x a ∧ 0 < x e ∧ q i < d a i ∧ d e i < q i := by
  obtain ⟨nn,unit,mean,_⟩ := fit
  have h := (mean i).trans (avg_const x unit (q i : ℝ)).symm
  have ht : x t * (d t i : ℝ) ≠ x t * (q i : ℝ) := fun bad =>
    ne (Nat.cast_injective (mul_left_cancel₀ pos.ne' bad))
  obtain ⟨e,low⟩ := opposite h ht
  obtain ⟨a,high⟩ := opposite h.symm ht.symm
  have pa : 0 < x a := lt_of_le_of_ne (nn a) (fun z => by simp [←z] at high)
  have pe : 0 < x e := lt_of_le_of_ne (nn e) (fun z => by simp [←z] at low)
  exact ⟨a,e,pa,pe,Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ pa).mp high),
    Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ pe).mp low)⟩

variable [Fintype ι] [DecidableEq ι]

/-- A minimizing distribution has zero excess. Moving the smaller mass of an
offending pair decreases the expectation even for irrational coefficients. -/
theorem Fit.clean (fit : Fit d c q b x)
    (ex : ∀ a e i, d e i < d a i → ∃ j, d a j < d e j ∧ ∃ r s,
      Step (d a) (d r) i j ∧ Step (d e) (d s) j i ∧ c r + c s ≤ c a + c e) :
    ∃ y, Fit d c q b y ∧ ∀ t, 0 < y t → d t = q := by
  let H := fun t => (Jensen.excess q (d t) : ℝ)
  obtain ⟨y,fy,low⟩ := fit.minimum H
  refine ⟨y,fy,?_⟩
  intro t ht
  funext i
  by_contra ne
  obtain ⟨a,e,pa,pe,hi,lo⟩ := fy.sides ht ne
  have ae : a ≠ e := by rintro rfl; omega
  obtain ⟨j,back,r,s,u,v,cheap⟩ := ex a e i (lo.trans hi)
  have drop : H r + H s < H a + H e := by
    unfold H
    rw [← Nat.cast_add,← Nat.cast_add,Nat.cast_lt]
    exact Jensen.drop q hi lo back u v
  obtain ⟨w,fw,better⟩ := fy.improve ae pa pe (Jensen.conserved u v) cheap drop
  exact better.not_ge (low w fw)

end EF.Measure
end
