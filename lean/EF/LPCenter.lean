module
public import EF.LPCenterMix

/-! Prescribing the distance of an optimal marginal from an incidence
vector costs just one additional integer row. -/
@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [DecidableEq α] {δ : Type v}
  {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
  {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

namespace Center

/-- The new row records distance from A, up to the constant |A|. -/
def rows (w : α → δ → ℤ) (A : Finset α) (e : α) : Option δ → ℤ
  | none => if e ∈ A then -1 else 1
  | some a => w e a

def rhs (b : δ → ℝ) (A : Finset α) (P : ℝ) : Option δ → ℝ
  | none => P - A.card
  | some a => b a

def score (𝓑 : Finset (Finset α)) (w : α → δ → ℤ) (A : Finset α) (C : ↥𝓑) : ℝ :=
  col 𝓑 (rows w A) C none

theorem distance [Fintype α] (h : Prob p) (w : α → δ → ℤ) (A : Finset α) :
    ∑ e, |marginal p e - inc A e| = (A.card : ℝ) + avg p (score 𝓑 w A) := by
  unfold score
  rw [Perturb.columns,← inc_sum A,← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  obtain ⟨mn,mx⟩ := Distance.box h e
  by_cases m : e ∈ A
  · simp only [inc,rows,ite_eq_left m,Int.cast_neg,Int.cast_one,
      abs_of_nonpos (sub_nonpos.mpr mx)]
    ring
  simp only [inc,rows,ite_eq_right m,Int.cast_one,sub_zero,abs_of_nonneg mn,mul_one,zero_add]

theorem slice (A : Finset α) (P : ℝ) :
    Feas (col 𝓑 (rows w A)) (rhs b A P) p ↔
      Feas (col 𝓑 w) b p ∧ avg p (score 𝓑 w A) = P - A.card := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun a ↦ h.2 (some a)⟩,h.2 none⟩
  rintro ⟨h,eq⟩
  refine ⟨h.1,?_⟩
  rintro (_|a)
  · exact eq
  exact h.2 a

/-- A vertex in the distance slice remains optimal for the original
problem, since the slice contains an original minimizer. -/
theorem constrained [Fintype α] (A : Finset α) (P : ℝ)
    {q r : ↥𝓑 → ℝ}
    (hq : Optimal (col 𝓑 w) (obj 𝓑 c) b q)
    (hr : Optimal (col 𝓑 w) (obj 𝓑 c) b r)
    (lo : (∑ e, |marginal q e - inc A e|) ≤ P)
    (hi : P ≤ ∑ e, |marginal r e - inc A e|) :
    ∃ p, Vertex c (rows w A) (rhs b A P) p ∧ Optimal (col 𝓑 w) (obj 𝓑 c) b p ∧
      (∑ e, |marginal p e - inc A e|) = P := by
  rw [distance hq.1.1 w A] at lo
  rw [distance hr.1.1 w A] at hi
  obtain ⟨x,hx,eq⟩ := between hq hr (score 𝓑 w A) (P - A.card)
    (by linarith only [lo]) (by linarith only [hi])
  have fx : Feas (col 𝓑 (rows w A)) (rhs b A P) x := (slice A P).mpr ⟨hx.1,eq⟩
  obtain ⟨p,hp⟩ := exists_vertex fx c
  obtain ⟨fp,ep⟩ := (slice A P).mp hp.1.1
  refine ⟨p,hp,⟨fp,fun y hy ↦ (hp.1.2 x fx).trans (hx.2 y hy)⟩,?_⟩
  rw [distance fp.1 w A,ep]
  ring

end Center

/-- Two optimal marginals straddling a prescribed distance yield an
optimal marginal at exactly that distance with at most 2(m+1) varying
coordinates. The new point is extreme in the slice. -/
theorem center [Fintype α] [Fintype δ] (v : Valued 𝓑 c) (A : Finset α) (P : ℝ)
    {q r : ↥𝓑 → ℝ}
    (hq : Optimal (col 𝓑 w) (obj 𝓑 c) b q)
    (hr : Optimal (col 𝓑 w) (obj 𝓑 c) b r)
    (lo : (∑ e, |marginal q e - inc A e|) ≤ P)
    (hi : P ≤ ∑ e, |marginal r e - inc A e|) :
    ∃ p, Optimal (col 𝓑 w) (obj 𝓑 c) b p ∧
      (∑ e, |marginal p e - inc A e|) = P ∧
      ∃ S : Finset α, S.card ≤ 2 * (Fintype.card δ + 1) ∧ ∀ e, varies p e → e ∈ S := by
  obtain ⟨p,vertex,opt,eq⟩ := Center.constrained A P hq hr lo hi
  obtain ⟨S,small,cover⟩ := vertex.sparse v
  rw [Fintype.card_option] at small
  exact ⟨p,opt,eq,S,small,cover⟩

end EF.LP
end
