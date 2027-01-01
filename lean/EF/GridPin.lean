module
public import EF.GridTransfer

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
open scoped Classical
universe u v z
variable {ι : Type u} [DecidableEq ι] {α : Type v} [Fintype α] [DecidableEq α]
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {l : ι → ℤ} {g : α → ι}
variable {p : ↥(family X l g) → ℝ} {δ : Type z} {w : ι → δ → ℤ} {b : δ → ℝ}

def pinned (w : ι → δ → ℤ) (i : ι) : δ ⊕ ι → ℤ :=
  Sum.elim (w i) (fun j => if i = j then 1 else 0)

/-- Optimize with all label means pinned. A vertex for the enlarged
system has at most one varying slot of each label. -/
theorem pin (m : MConvex X c)
    (h : Optimal (col (family X l g) (w ∘ g))
      (obj _ (fun A => c (point l g A))) b p) :
    ∃ q : ↥(family X l g) → ℝ,
      Optimal (col (family X l g) (w ∘ g)) (obj _ (fun A => c (point l g A))) b q ∧
      mean l g q = mean l g p ∧ ∀ e f, varies q e → varies q f → g e = g f → e = f := by
  let F := family X l g
  let v := pinned w ∘ g
  let d i := avg p (fun A => col F v A i)
  have hp : Feas (col F v) d p := ⟨h.1.1,fun _ => rfl⟩
  obtain ⟨q,hq⟩ := exists_vertex hp (fun A => c (point l g A))
  have fq : Feas (col F (w ∘ g)) b q :=
    ⟨hq.1.1.1,fun a => (hq.1.1.2 (.inl a)).trans (h.1.2 a)⟩
  refine ⟨q,⟨fq,fun r hr => (hq.1.2 _ hp).trans (h.2 r hr)⟩,?_,
    fun _ _ => same_label m hq⟩
  funext i
  have eq := (Distance.moment hq.1.1 (.inr i)).trans (Distance.moment hp (.inr i)).symm
  simp only [v,Function.comp_apply,pinned,Sum.elim_inr] at eq
  rw [mean_eq hq.1.1.1,mean_eq hp.1]
  simpa [sum_filter] using eq

variable {F : Finset (Finset α)} {q : ↥F → ℝ} {e : α}

omit [Fintype α] in
theorem varying_box (hp : Prob q) (u : varies q e) :
    0 < marginal q e ∧ marginal q e < 1 := by
  obtain ⟨A,B,pa,pb,ea,eb⟩ := u
  constructor
  · refine sum_pos' (fun C _ => mul_nonneg (hp.1 C) ?_) ⟨A,mem_univ _,?_⟩
    · simp only [inc]
      split <;> simp
    simpa [inc,ea] using pa
  rw [← hp.2]
  refine sum_lt_sum ?_ ⟨B,mem_univ _,?_⟩
  · intro C _
    simp only [inc]
    split
    · simp
    simpa using hp.1 C
  simpa [inc,eb] using pb

/-- The exact coordinate box. This form needs no rounding functions:
all integral inequalities in a single coordinate remain true. -/
def Box (x y : ι → ℝ) : Prop :=
  ∀ i, ∀ k : ℤ, ((k : ℝ) ≤ x i → (k : ℝ) ≤ y i) ∧ (x i ≤ k → y i ≤ k)

theorem unit_box {x y : ℝ} {n : ℤ} (lo : (n : ℝ) < x) (hi : x < n + 1)
    (a : (n : ℝ) ≤ y) (b : y ≤ n + 1) (k : ℤ) :
    ((k : ℝ) ≤ x → (k : ℝ) ≤ y) ∧ (x ≤ k → y ≤ k) := by
  constructor
  · intro h
    have lt : k < n + 1 := by exact_mod_cast h.trans_lt hi
    exact (show (k : ℝ) ≤ n by exact_mod_cast (show k ≤ n by omega)).trans a
  intro h
  have lt : n < k := by exact_mod_cast lo.trans_le h
  exact b.trans (by exact_mod_cast (show n+1 ≤ k by omega))

end EF.Grid
end
