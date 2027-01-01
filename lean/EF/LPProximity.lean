module
public import EF.LPSparse
public import EF.LPDual
public import EF.Nearby

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

def radius (m Δ d : ℕ) : ℕ :=
  2 * m + 2 * ((4 * m * Δ + 1)^m * (((2 * Δ + 1)^m)^2 + (m + d)))

/-- The continuous and integer targets may differ. Extremality concerns
marginals, and there is no sparsity requirement on the distribution. -/
theorem proximity (val : Valued 𝓑 c) (h : Vertex c w b p)
    (Δ d : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) (s : δ → ℤ)
    (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, w e a) = s a)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * (2 * (Δ : ℝ))) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c B ≤ c C) ∧
      (∑ e, |marginal p e - inc B e|) ≤ (radius (Fintype.card δ) Δ d : ℝ) := by
  obtain ⟨A,ha,dist,err⟩ := h.reference val Δ bd
  obtain ⟨t,dual⟩ := h.1.dual
  let m := Fintype.card δ
  have low : ∀ C ∈ 𝓑, c A.val + ∑ e ∈ A.val, toll w t e ≤ c C + ∑ e ∈ C, toll w t e := by
    intro C hc
    rw [toll_eq,toll_eq]
    exact dual A ha ⟨C,hc⟩
  have diff (a : δ) : |(∑ e ∈ A.val, w e a) - s a| ≤
      ((m+d:ℕ) : ℤ) * (2 * (Δ:ℤ)) := by
    have h' : |wt w A.val a - (s a:ℝ)| ≤ ((m+d:ℕ) : ℝ) * (2 * (Δ:ℝ)) := by
      refine (abs_sub_le _ (b a) _).trans ?_
      rw [Nat.cast_add]
      dsimp [m]
      linarith only [err a, gap a]
    rw [weight_eq] at h'
    exact_mod_cast h'
  obtain ⟨B,hb,eq,best,size⟩ := nearby (val.price (toll w t)) A.property low w Δ
    (m+d) (fun _ _ e _ a => bd e a) s reach diff
  refine ⟨B,hb,eq,?_,?_⟩
  · intro C hc hit
    have h' := best C hc hit
    rw [same_toll t eq hit] at h'
    exact le_of_add_le_add_right h'
  · refine (dist_bound (marginal p) A.val B (val.card_eq A.property hb)).trans ?_
    have s' : ((A.val \ B).card : ℝ) ≤
        (↑((4*m*Δ+1)^m * (((2*Δ+1)^m)^2 + (m+d)) : ℕ) : ℝ) := by
      exact_mod_cast size
    rw [radius,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact add_le_add dist (mul_le_mul_of_nonneg_left s' (by norm_num))

end EF.LP
