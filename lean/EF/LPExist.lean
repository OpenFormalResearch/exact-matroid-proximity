module
public import EF.LPProximity

/-! Existence of an extreme optimal marginal. Minimize the original
cost, then maximize the sum of squared marginal coordinates on the
compact set of minimizers. The constraint index can be arbitrary. -/
@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v z

namespace Existence

variable {τ : Type z} [Fintype τ] {δ : Type v} {v : τ → δ → ℝ}
  {b : δ → ℝ} {p : τ → ℝ}

theorem compact_feas (v : τ → δ → ℝ) (b : δ → ℝ) :
    IsCompact {x | Feas v b x} := by
  have closed : IsClosed {x | Feas v b x} := by
    change IsClosed (({x : τ → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1}) ∩
      {x | ∀ a, avg x (fun i ↦ v i a) = b a})
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_eq (avg_continuous _) continuous_const
  refine (isCompact_Icc (a := (0 : τ → ℝ)) (b := 1)).of_isClosed_subset closed ?_
  intro x hx
  obtain ⟨⟨nn,unit⟩,_⟩ := hx
  exact ⟨nn,fun i ↦ (single_le_sum (fun j _ ↦ nn j) (mem_univ i)).trans_eq unit⟩

/-- Any continuous secondary statistic can be maximized over the
original price minimizers. -/
theorem optimal_max (h : Feas v b p) (c : τ → ℝ) (g : (τ → ℝ) → ℝ)
    (cont : Continuous g) :
    ∃ q, Optimal v c b q ∧ ∀ x, Optimal v c b x → g x ≤ g q := by
  have compact := compact_feas v b
  obtain ⟨a,ha,low⟩ := compact.exists_isMinOn ⟨p,h⟩ (avg_continuous c).continuousOn
  let S := {x | Feas v b x} ∩ {x | avg x c = avg a c}
  have cS : IsCompact S := compact.inter_right (isClosed_eq (avg_continuous c) continuous_const)
  obtain ⟨q,⟨fq,eq⟩,best⟩ := cS.exists_isMaxOn ⟨a,ha,rfl⟩ cont.continuousOn
  have price : avg q c = avg a c := eq
  refine ⟨q,⟨fq,fun x hx ↦ price.trans_le (low hx)⟩,fun x hx ↦ ?_⟩
  exact best (show x ∈ S from ⟨hx.1,le_antisymm (hx.2 a ha) (low hx.1)⟩)

variable {α : Type u} [Fintype α] [DecidableEq α] {𝓑 : Finset (Finset α)}

def energy (p : ↥𝓑 → ℝ) : ℝ := ∑ e, (marginal p e)^2

theorem continuous_energy : Continuous (energy (𝓑 := 𝓑)) := by
  unfold energy marginal
  exact continuous_finsetSum _ fun _ _ ↦ (avg_continuous _).pow 2

theorem extreme {p q r : ↥𝓑 → ℝ} (left : energy q ≤ energy p) (right : energy r ≤ energy p)
    (mid : ∀ e, marginal q e + marginal r e = 2 * marginal p e) :
    ∀ e, marginal q e = marginal p e := by
  have identity (e : α) :
      marginal q e ^ 2 + marginal r e ^ 2 =
      marginal p e ^ 2 + marginal p e ^ 2 + 2 * (marginal q e - marginal p e)^2 := by
    rw [show marginal r e = 2 * marginal p e - marginal q e by linarith only [mid e]]
    ring
  intro e
  by_contra ne
  have bound := add_le_add left right
  apply bound.not_gt
  unfold energy
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_lt_sum ?_ ⟨e,mem_univ _,?_⟩
  · intro i _
    rw [identity i]
    linarith only [sq_nonneg (marginal q i - marginal p i)]
  rw [identity e]
  linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

end Existence

/-- Feasibility suffices for existence of an optimum whose marginal
is extreme among optimal marginals. -/
theorem exists_vertex {α : Type u} [Fintype α] [DecidableEq α] {𝓑 : Finset (Finset α)}
    {δ : Type v} {w : α → δ → ℤ} {b : δ → ℝ} {p : ↥𝓑 → ℝ}
    (h : Feas (col 𝓑 w) b p) (c : Finset α → ℝ) :
    ∃ q : ↥𝓑 → ℝ, Vertex c w b q := by
  obtain ⟨q,opt,best⟩ := Existence.optimal_max h (obj 𝓑 c)
    Existence.energy Existence.continuous_energy
  exact ⟨q,opt,fun x y hx hy ↦ Existence.extreme (best x hx) (best y hy)⟩

end EF.LP
end
