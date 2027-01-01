module
public import EF.LPSensitivity
public import EF.SharpLPMean

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

/-- One extra real slice may be imposed before choosing the vertex.
Averaging over the support absorbs the additional two varying slots. -/
theorem sparse_proximity (val : Valued 𝓑 c) (h : Optimal (col 𝓑 w) (obj 𝓑 c) b p)
    (pos : 1 ≤ Fintype.card δ)
    (S : Finset α) (small : S.card ≤ 2 * (Fintype.card δ + 1))
    (cover : ∀ e, varies p e → e ∈ S)
    (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) (s : δ → ℤ)
    (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, w e a) = s a)
    (tgt : ∀ a, b a = (s a : ℝ)) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c B ≤ c C) ∧
      (∑ e, |marginal p e - inc B e|) ≤ (radius (Fintype.card δ) Δ 0 : ℝ) := by
  have sz : S.card ≤ 4 * Fintype.card δ := by omega
  have sz' : (S.card : ℝ) ≤ 4 * (Fintype.card δ : ℝ) := by exact_mod_cast sz
  have avg := Distance.average_bound h.1.1 S cover
  have low' := avg.trans (show (S.card : ℝ) * (1/2) ≤ 2 * (Fintype.card δ : ℝ) by linarith)
  obtain ⟨A,ha,dist⟩ := Distance.pick h.1.1 _ _ low'
  obtain ⟨t,dual⟩ := h.dual
  let m := Fintype.card δ
  have low : ∀ C ∈ 𝓑, c A.val + ∑ e ∈ A.val, toll w t e ≤ c C + ∑ e ∈ C, toll w t e := by
    intro C hc
    rw [toll_eq,toll_eq]
    exact dual A ha ⟨C,hc⟩
  have diff (a : δ) : |(∑ e ∈ A.val, w e a) - s a| ≤
      ((m:ℕ) : ℤ) * (2 * (Δ:ℤ)) := by
    have h' : |wt w A.val a - (s a:ℝ)| ≤ ((m:ℕ) : ℝ) * (2 * (Δ:ℝ)) := by
      rw [← tgt a]
      apply (Distance.error h.1 A Δ bd a).trans
      exact (mul_le_mul_of_nonneg_right dist (Nat.cast_nonneg Δ)).trans_eq (by unfold m; ring)
    rw [weight_eq] at h'
    exact_mod_cast h'
  obtain ⟨B,hb,eq,best,size⟩ := nearby (val.price (toll w t)) A.property low w Δ
    (m+0) (fun _ _ e _ a => bd e a) s reach diff
  refine ⟨B,hb,eq,?_,?_⟩
  · intro C hc hit
    have h' := best C hc hit
    rw [same_toll t eq hit] at h'
    exact le_of_add_le_add_right h'
  · refine (dist_bound (marginal p) A.val B (val.card_eq A.property hb)).trans ?_
    have s' : ((A.val \ B).card : ℝ) ≤
        (↑((4*m*Δ+1)^m * (((2*Δ+1)^m)^2 + (m+0)) : ℕ) : ℝ) := by
      exact_mod_cast size
    rw [radius,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact add_le_add dist (mul_le_mul_of_nonneg_left s' (by norm_num))

end EF.LP

