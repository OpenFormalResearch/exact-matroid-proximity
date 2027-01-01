module
-- Reuse the same generated equation and congruence proofs across branches.
public import EF.LPSwap
public import EF.LPStep

/-! Small moves in the probability simplex. A cone condition at the
zero coordinates suffices because the family of coordinates is finite. -/
@[expose] public section
noncomputable section
namespace EF.LP.Perturb
open Finset EF.Measure
universe u v z

variable {τ : Type z}

def shift (p q : τ → ℝ) (t : ℝ) := fun i ↦ p i + t * q i

private theorem coordinate {x y : ℝ} (nn : 0 ≤ x) (ok : x = 0 → 0 ≤ y) :
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → 0 ≤ x + s * y := by
  by_cases hy : 0 ≤ y
  · exact ⟨1,one_pos,fun _ hs _ ↦ add_nonneg nn (mul_nonneg hs hy)⟩
  have hx : 0 < x := lt_of_le_of_ne nn fun h ↦ hy (ok h.symm)
  have hn : 0 < -y := neg_pos.mpr (lt_of_not_ge hy)
  refine ⟨x / (-y),div_pos hx hn,fun s _ le ↦ ?_⟩
  have small := (le_div_iff₀ hn).mp le
  linarith only [small]

theorem radius [Fintype τ] {p q : τ → ℝ} (nn : ∀ i, 0 ≤ p i)
    (ok : ∀ i, p i = 0 → 0 ≤ q i) :
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ i, 0 ≤ shift p q s i := by
  classical
  have all (S : Finset τ) :
      ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ i ∈ S, 0 ≤ shift p q s i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨a,pa,good⟩ := ih
      obtain ⟨b,pb,extra⟩ := coordinate (nn i) (ok i)
      refine ⟨min a b,lt_min pa pb,fun s ps le j hj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl|m
      · exact extra s ps (le.trans (min_le_right _ _))
      exact good s ps (le.trans (min_le_left _ _)) j m
  obtain ⟨t,pt,good⟩ := all univ
  exact ⟨t,pt,fun s ps le i ↦ good s ps le i (mem_univ _)⟩

theorem avg_shift [Fintype τ] (p q : τ → ℝ) (t : ℝ) (f : τ → ℝ) :
    avg (shift p q t) f = avg p f + t * avg q f := by
  unfold avg shift
  simp_rw [add_mul,mul_assoc]
  rw [sum_add_distrib,← mul_sum]

variable {α : Type u} [DecidableEq α] {δ : Type v} {𝓑 : Finset (Finset α)}
  {p q : ↥𝓑 → ℝ} {t : ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

theorem marg_shift (p q : ↥𝓑 → ℝ) (t : ℝ) (e : α) :
    marginal (shift p q t) e = marginal p e + t * marginal q e :=
  avg_shift _ _ _ _

private theorem wt_all [Fintype α] (w : α → δ → ℤ) (C : Finset α) (a : δ) :
    wt w C a = ∑ e, inc C e * (w e a : ℝ) := by
  have eq : univ.filter (fun e ↦ e ∈ C) = C := by ext; simp
  simp only [wt,inc,ite_mul,one_mul,zero_mul,← sum_filter,eq]

theorem columns [Fintype α] (w : α → δ → ℤ) (q : ↥𝓑 → ℝ) (a : δ) :
    avg q (fun C ↦ col 𝓑 w C a) = ∑ e, marginal q e * (w e a : ℝ) := by
  unfold col
  simp_rw [wt_all]
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [marginal,avg,sum_mul]
  exact sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

omit [DecidableEq α] in
theorem feasible (base : Feas (col 𝓑 w) b p) (hc : Cone p q)
    (flat : ∀ a, avg q (fun C ↦ col 𝓑 w C a) = 0)
    (nn : ∀ C, 0 ≤ shift p q t C) : Feas (col 𝓑 w) b (shift p q t) := by
  refine ⟨⟨nn,?_⟩,fun a ↦ ?_⟩
  · unfold shift
    rw [sum_add_distrib,← mul_sum,base.1.2,hc.1,mul_zero,add_zero]
  rw [avg_shift,base.2 a,flat a,mul_zero,add_zero]

end EF.LP.Perturb
end
