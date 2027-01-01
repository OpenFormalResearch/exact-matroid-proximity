module
-- Reuse the same generated equation and congruence proofs across branches.
public import EF.LPSpan
public import EF.LPStep

/-!
# Paired exchange directions at a distribution

An elementary exchange removes mass only from a positive atom in each
direction. The two resulting cost changes have nonpositive sum. Positive
scaling and addition preserve that inequality and the tangent constraints.
For a negative coefficient the two witnesses exchange roles.
-/

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [DecidableEq α] {𝓑 : Finset (Finset α)}
  {p : ↥𝓑 → ℝ} {c : Finset α → ℝ}

namespace Swap

theorem avg_pair {β : Type v} [Fintype β] [DecidableEq β] (C D : β) (g : β → ℝ) :
    avg (pair C D) g = g D - g C := by
  simp [avg, pair, sub_mul, sum_sub_distrib, ite_mul]

theorem cone_pair {C : ↥𝓑} (pos : 0 < p C) (D : ↥𝓑) : Cone p (pair C D) := by
  constructor
  · simp [pair, sum_sub_distrib]
  · intro B hB
    have ne : B ≠ C := fun h => pos.ne' (h ▸ hB)
    unfold pair
    rw [ite_eq_right ne, sub_zero]
    split <;> simp

theorem inc_swap {B : Finset α} {e f : α} (he : e ∈ B) (hf : f ∉ B) (j : α) :
    inc (insert f (B.erase e)) j - inc B j = pair e f j := by
  have ne : e ≠ f := fun h => hf (h ▸ he)
  by_cases hj : j = e
  · subst j
    simp [inc, pair, he, ne]
  by_cases hk : j = f
  · subst j
    simp [inc, pair, hf, ne.symm]
  simp [inc, pair, hj, hk]

end Swap

/-- Every coordinate that varies in the positive support belongs to
a two-coordinate direction furnished by symmetric valuated exchange. -/
theorem step_pair (val : Valued 𝓑 c) {e : α} (he : varies p e) :
    ∃ f, e ≠ f ∧ Step p c (pair e f) := by
  obtain ⟨C,D,hC,hD,ec,ed⟩ := he
  obtain ⟨f,hf,hU,hV,price⟩ :=
    val C.val C.property D.val D.property e (mem_sdiff.mpr ⟨ec,ed⟩)
  obtain ⟨fd,fc⟩ := mem_sdiff.mp hf
  let U : ↥𝓑 := ⟨insert f (C.val.erase e),hU⟩
  let V : ↥𝓑 := ⟨insert e (D.val.erase f),hV⟩
  refine ⟨f,fun h => fc (h ▸ ec),pair C U,pair D V,Swap.cone_pair hC U,
    Swap.cone_pair hD V,?_,?_,?_⟩
  · intro j
    rw [marginal, Swap.avg_pair]
    exact Swap.inc_swap ec fc j
  · intro j
    rw [marginal, Swap.avg_pair]
    exact (Swap.inc_swap fd ed j).trans (neg_sub _ _).symm
  · rw [Swap.avg_pair, Swap.avg_pair]
    change c (insert f (C.val.erase e)) - c C.val +
      (c (insert e (D.val.erase f)) - c D.val) ≤ 0
    linarith only [price]

namespace Swap
variable {d t : α → ℝ}

theorem zero (p : ↥𝓑 → ℝ) (c : Finset α → ℝ) : Step p c (fun _ => 0) := by
  refine ⟨fun _ => 0,fun _ => 0,?_⟩
  simp [Cone, marginal, avg]

theorem reverse (h : Step p c d) : Step p c (fun e => -d e) := by
  obtain ⟨q,r,hq,hr,mq,mr,price⟩ := h
  refine ⟨r,q,hr,hq,mr,fun e => ?_,?_⟩
  · rw [neg_neg, mq]
  · rw [add_comm]
    exact price

omit [DecidableEq α] in
theorem scale_avg (q g : ↥𝓑 → ℝ) (z : ℝ) :
    avg (fun C => z * q C) g = z * avg q g := by
  simp only [avg, mul_sum, mul_assoc]

omit [DecidableEq α] in
theorem scale_cone {q : ↥𝓑 → ℝ} (h : Cone p q) {z : ℝ} (hz : 0 ≤ z) :
    Cone p (fun C => z * q C) := by
  refine ⟨?_,fun C hc => mul_nonneg hz (h.2 C hc)⟩
  rw [← mul_sum, h.1, mul_zero]

theorem scale_nonneg (h : Step p c d) {z : ℝ} (hz : 0 ≤ z) :
    Step p c (fun e => z * d e) := by
  obtain ⟨q,r,hq,hr,mq,mr,price⟩ := h
  refine ⟨_,_,scale_cone hq hz,scale_cone hr hz,?_,?_,?_⟩
  · intro e
    rw [marginal, scale_avg, ← marginal, mq]
  · intro e
    rw [marginal, scale_avg, ← marginal, mr, mul_neg]
  · rw [scale_avg, scale_avg, ← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos hz price

theorem scale (h : Step p c d) (z : ℝ) : Step p c (fun e => z * d e) := by
  rcases le_total 0 z with hz | hz
  · exact scale_nonneg h hz
  · simpa only [neg_mul_neg] using scale_nonneg (reverse h) (neg_nonneg.mpr hz)

omit [DecidableEq α] in
theorem add_avg (q r g : ↥𝓑 → ℝ) :
    avg (fun C => q C + r C) g = avg q g + avg r g := by
  simp only [avg, add_mul, sum_add_distrib]

omit [DecidableEq α] in
theorem add_cone {q r : ↥𝓑 → ℝ} (hq : Cone p q) (hr : Cone p r) :
    Cone p (fun C => q C + r C) := by
  refine ⟨?_,fun C hc => add_nonneg (hq.2 C hc) (hr.2 C hc)⟩
  rw [sum_add_distrib, hq.1, hr.1, zero_add]

theorem add (hd : Step p c d) (ht : Step p c t) :
    Step p c (fun e => d e + t e) := by
  obtain ⟨q,r,hq,hr,mq,mr,price⟩ := hd
  obtain ⟨s,u,hs,hu,ms,mu,cost⟩ := ht
  refine ⟨_,_,add_cone hq hs,add_cone hr hu,?_,?_,?_⟩
  · intro e
    rw [marginal, add_avg, ← marginal, ← marginal, mq, ms]
  · intro e
    rw [marginal, add_avg, ← marginal, ← marginal, mr, mu, neg_add]
  · rw [add_avg, add_avg, add_add_add_comm]
    exact add_nonpos price cost

end Swap

/-- The admissible directions are closed under arbitrary finite real
linear combinations. In particular, no sign condition on z is imposed. -/
theorem step_sum {ι : Type v} [Fintype ι] {d : ι → α → ℝ}
    (h : ∀ i, Step p c (d i)) (z : ι → ℝ) :
    Step p c (fun e => ∑ i, z i * d i e) := by
  classical
  suffices hsum : ∀ s : Finset ι, Step p c (fun e => ∑ i ∈ s, z i * d i e) from
    hsum univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Swap.zero p c
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact Swap.add (Swap.scale (h i) (z i)) ih

end EF.LP
end
