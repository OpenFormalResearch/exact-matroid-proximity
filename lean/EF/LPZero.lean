module
public import EF.LPZeroMove

/-! Any balanced two-sided step in the weight kernel vanishes at an
extreme optimal marginal. The representing distribution need not itself
be an extreme point. -/
@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v z

namespace Perturb

/-- Minimality of the centre and the combined price bound force
both feasible endpoints to be optimal. -/
theorem endpoints {τ : Type z} [Fintype τ] {δ : Type v}
    {v : τ → δ → ℝ} {c : τ → ℝ} {b : δ → ℝ} {p q r : τ → ℝ} {t : ℝ}
    (opt : Optimal v c b p) (ht : 0 ≤ t)
    (fq : Feas v b (shift p q t)) (fr : Feas v b (shift p r t))
    (le : avg q c + avg r c ≤ 0) :
    Optimal v c b (shift p q t) ∧ Optimal v c b (shift p r t) := by
  have left := opt.2 _ fq
  have right := opt.2 _ fr
  have bound : avg (shift p q t) c + avg (shift p r t) c ≤ 2 * avg p c := by
    rw [avg_shift,avg_shift]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht le]
  refine ⟨⟨fq,fun y hy ↦ le_trans ?_ (opt.2 y hy)⟩,
    ⟨fr,fun y hy ↦ le_trans ?_ (opt.2 y hy)⟩⟩
  · linarith only [right,bound]
  linarith only [left,bound]

end Perturb

open Perturb

/-- A step in a weight-neutral direction is trivial at a vertex. -/
theorem Vertex.zero {α : Type u} [Fintype α] [DecidableEq α] {𝓑 : Finset (Finset α)}
    {p : ↥𝓑 → ℝ} {c : Finset α → ℝ} {δ : Type v} {w : α → δ → ℤ} {b : δ → ℝ}
    (h : Vertex c w b p) {d : α → ℝ} (st : Step p c d)
    (ker : ∀ a, (∑ e, d e * (w e a : ℝ)) = 0) : ∀ e, d e = 0 := by
  obtain ⟨q,r,cq,cr,plus,minus,cost⟩ := st
  obtain ⟨x,px,mq⟩ := radius h.1.1.1.1 cq.2
  obtain ⟨y,py,mr⟩ := radius h.1.1.1.1 cr.2
  let t := min x y
  have pt : 0 < t := lt_min px py
  have fq : Feas (col 𝓑 w) b (shift p q t) := by
    refine feasible h.1.1 cq ?_ (mq _ pt.le (min_le_left _ _))
    intro a
    rw [columns]
    simp_rw [plus]
    exact ker a
  have fr : Feas (col 𝓑 w) b (shift p r t) := by
    refine feasible h.1.1 cr ?_ (mr _ pt.le (min_le_right _ _))
    intro a
    rw [columns]
    simp_rw [minus,neg_mul]
    rw [sum_neg_distrib,ker a,neg_zero]
  obtain ⟨oq,orr⟩ := endpoints h.1 pt.le fq fr cost
  have mid (e : α) :
      marginal (shift p q t) e + marginal (shift p r t) e = 2 * marginal p e := by
    rw [marg_shift,marg_shift,plus,minus]
    ring
  intro e
  have eq := h.2 _ _ oq orr mid e
  rw [marg_shift,plus,add_eq_left] at eq
  exact (mul_eq_zero.mp eq).resolve_left pt.ne'

end EF.LP
end
