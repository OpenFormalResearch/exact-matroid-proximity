module
-- Reuse the same generated equation and congruence proofs across branches.
public import EF.LPZeroMove
public import EF.LPDefs

/-! A positive-probability member agrees with the marginal outside the
coordinates where two positive-probability members differ. -/
@[expose] public section
namespace EF.LP.Distance
open Finset EF.Measure
universe u
variable {α : Type u} [DecidableEq α] {𝓑 : Finset (Finset α)}
  {p : ↥𝓑 → ℝ} {A : ↥𝓑} {e : α}

theorem constant (h : Prob p) (ha : 0 < p A) (same : ¬ varies p e) :
    marginal p e = inc A.val e := by
  refine Eq.trans ?_ (avg_const p h.2 (inc A.val e))
  refine sum_congr rfl fun C _ ↦ ?_
  rcases (h.1 C).eq_or_lt with z | pos
  · simp [← z]
  have eq : e ∈ C.val ↔ e ∈ A.val :=
    ⟨fun hc ↦ by_contra fun na ↦ same ⟨C,A,pos,ha,hc,na⟩,
     fun ea ↦ by_contra fun nc ↦ same ⟨A,C,ha,pos,ea,nc⟩⟩
  simp only [inc,eq]

theorem box (h : Prob p) (e : α) : 0 ≤ marginal p e ∧ marginal p e ≤ 1 := by
  constructor
  · refine sum_nonneg fun C _ ↦ mul_nonneg (h.1 C) ?_
    simp only [inc]
    split <;> simp
  refine le_trans ?_ h.2.le
  refine sum_le_sum fun C _ ↦ ?_
  simp only [inc]
  split
  · rw [mul_one]
  rw [mul_zero]
  exact h.1 C

theorem unit (h : Prob p) (A : ↥𝓑) (e : α) : |marginal p e - inc A.val e| ≤ 1 := by
  obtain ⟨lo,hi⟩ := box h e
  rw [abs_le,inc]
  split <;> constructor <;> linarith

theorem distance [Fintype α] (h : Prob p) (ha : 0 < p A) (S : Finset α)
    (cover : ∀ e, varies p e → e ∈ S) :
    (∑ e, |marginal p e - inc A.val e|) ≤ (S.card : ℝ) := by
  have off : ∀ e ∈ (univ : Finset α), e ∉ S → |marginal p e - inc A.val e| = 0 := by
    intro e _ out
    rw [constant h ha (fun var ↦ out (cover e var)),sub_self,abs_zero]
  rw [← sum_subset (subset_univ S) off]
  have le := sum_le_card_nsmul S (fun e ↦ |marginal p e - inc A.val e|) 1
    (fun e _ ↦ unit h A e)
  simpa only [nsmul_eq_mul,mul_one] using le

end EF.LP.Distance
