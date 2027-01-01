module
public import EF.LPBridge
public import EF.LPSpan
public import EF.LPSwap
public import EF.LPZero
public import EF.LPDist

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

/-- Variation is determined by a small set of coordinates. No assumption
on the number of atoms in the representing measure is needed. -/
theorem Vertex.sparse (h : Vertex c w b p) (val : Valued 𝓑 c) :
    ∃ S : Finset α, S.card ≤ 2 * Fintype.card δ ∧ ∀ e, varies p e → e ∈ S := by
  classical
  let S := univ.filter (varies p)
  have all (i : ↥S) : ∃ f, i.val ≠ f ∧ Step p c (pair i.val f) :=
    step_pair val (mem_filter.mp i.property).2
  choose f ne good using all
  refine ⟨S,pair_card S f ne w ?_,fun _ h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  intro z ker
  exact h.zero (step_sum good z) ker

theorem Vertex.reference (h : Vertex c w b p) (val : Valued 𝓑 c)
    (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) :
    ∃ A : ↥𝓑, 0 < p A ∧
      (∑ e, |marginal p e - inc A.val e|) ≤ 2 * (Fintype.card δ : ℝ) ∧
      ∀ a, |wt w A.val a - b a| ≤ 2 * (Fintype.card δ : ℝ) * (Δ : ℝ) := by
  obtain ⟨A,ha⟩ := h.1.1.1.witness
  obtain ⟨S,small,cover⟩ := h.sparse val
  have sz : (S.card : ℝ) ≤ 2 * (Fintype.card δ : ℝ) := by exact_mod_cast small
  obtain ⟨d,bds⟩ := limits h.1.1 A ha S cover Δ bd
  exact ⟨A,ha,d.trans sz,fun a => (bds a).trans
    (mul_le_mul_of_nonneg_right sz (Nat.cast_nonneg _))⟩

end EF.LP
