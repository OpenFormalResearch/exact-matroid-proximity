module
public import EF.SharpFace

@[expose] public section
noncomputable section
namespace EF.LP.Face
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v}
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p q r z : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ} {S : Finset α}

def dist (A : Finset α) (p : ↥𝓑 → ℝ) := ∑ e, |marginal p e - inc A e|

theorem continuous (A : Finset α) : Continuous (dist (𝓑 := 𝓑) A) := by
  unfold dist marginal
  exact continuous_finsetSum _ fun _ _ => ((avg_continuous _).sub continuous_const).abs

theorem affine (A : Finset α) (q r z : ↥𝓑 → ℝ) (hq : Prob q) (hr : Prob r) (hz : Prob z)
    (mid : ∀ e, marginal q e + marginal r e = 2 * marginal z e) :
    dist A q + dist A r = 2 * dist A z := by
  unfold dist
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨ql,qu⟩ := Distance.box hq e
  obtain ⟨rl,ru⟩ := Distance.box hr e
  obtain ⟨zl,zu⟩ := Distance.box hz e
  by_cases a : e ∈ A
  · rw [inc,ite_eq_left a,abs_of_nonpos (sub_nonpos.mpr qu),
      abs_of_nonpos (sub_nonpos.mpr ru),abs_of_nonpos (sub_nonpos.mpr zu)]
    linarith only [mid e]
  rw [inc,ite_eq_right a,sub_zero,sub_zero,sub_zero,abs_of_nonneg ql,
    abs_of_nonneg rl,abs_of_nonneg zl]
  exact mid e

theorem diameter (hq : Prob q) (hr : Prob r) (fq : Fixed p S q) (fr : Fixed p S r) :
    (∑ e, |marginal q e - marginal r e|) ≤ (S.card : ℝ) := by
  have off (e) (_ : e ∈ univ) (n : e ∉ S) : |marginal q e - marginal r e| = 0 := by
    rw [fq e n,fr e n,sub_self,abs_zero]
  rw [← sum_subset (subset_univ S) off]
  apply le_trans (b := ∑ _ ∈ S, (1 : ℝ))
  · refine sum_le_sum fun e _ => ?_
    obtain ⟨ql,qu⟩ := Distance.box hq e
    obtain ⟨rl,ru⟩ := Distance.box hr e
    rw [abs_le]
    constructor <;> linarith
  simp

/-- A sparse optimal marginal is bracketed in distance by two optimal
vertices. Their distance is at most the number of varying coordinates. -/
theorem straddle (hp : Optimal (col 𝓑 w) (obj 𝓑 c) b p) (cover : ∀ e, varies p e → e ∈ S)
    (A : Finset α) :
    ∃ q r : ↥𝓑 → ℝ, Vertex c w b q ∧ Vertex c w b r ∧
      (∑ e, |marginal q e - inc A e|) ≤ ∑ e, |marginal p e - inc A e| ∧
      (∑ e, |marginal p e - inc A e|) ≤ ∑ e, |marginal r e - inc A e| ∧
      (∑ e, |marginal q e - marginal r e|) ≤ (S.card : ℝ) := by
  obtain ⟨r,vr,fr,hi⟩ := vertex hp cover (dist A) (continuous A) (affine A)
  obtain ⟨q,vq,fq,lo⟩ := vertex hp cover (fun t => -dist A t) (continuous A).neg (by
    intro i j k m n o eq
    rw [← neg_add,affine A i j k m n o eq,mul_neg])
  exact ⟨q,r,vq,vr,neg_le_neg_iff.mp lo,hi,diameter vq.1.1.1 vr.1.1.1 fq fr⟩

end EF.LP.Face
end
