module
public import EF.LPProximity

/-!
# Selecting a prescribed basis among ties

Charge a small positive price on each element outside A. The sum of these
charges is strictly smaller than every positive cost gap. Equal cardinality
then ensures that the only basis paying no charge is A.
-/

@[expose] public section
namespace EF.LP
open Finset
universe u

/-- A modular perturbation preserving strict comparisons and selecting
A uniquely among all bases whose original costs are at least that of A. -/
theorem break_tie {α : Type u} [Fintype α] [DecidableEq α]
    {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
    (v : Valued 𝓑 c) {A : Finset α} (ha : A ∈ 𝓑) :
    ∃ c' : Finset α → ℝ, Valued 𝓑 c' ∧
      (∀ B ∈ 𝓑, ∀ C ∈ 𝓑, c' B ≤ c' C → c B ≤ c C) ∧
      (∀ B ∈ 𝓑, c A ≤ c B → c' B ≤ c' A → B = A) := by
  -- The fallback value also covers a constant valuation.
  let gap (x : Finset α × Finset α) :=
    if c x.2 < c x.1 then c x.1 - c x.2 else (1 : ℝ)
  obtain ⟨x,_,small⟩ := exists_min_image (𝓑 ×ˢ 𝓑) gap
    ⟨(A,A),mem_product.mpr ⟨ha,ha⟩⟩
  have pos : 0 < gap x := by
    unfold gap
    split
    · exact sub_pos.mpr ‹_›
    · exact zero_lt_one
  let n := (Fintype.card α : ℝ)
  have hn : 0 < n + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  let ε := gap x / (n + 1)
  have he : 0 < ε := div_pos pos hn
  have scale : ε * (n + 1) = gap x := div_mul_cancel₀ _ hn.ne'
  let w (e : α) := if e ∈ A then (0 : ℝ) else ε
  have nn (e : α) : 0 ≤ w e := by
    unfold w
    split
    · exact le_rfl
    · exact he.le
  have upper (B : Finset α) : ∑ e ∈ B, w e < gap x := by
    calc
      _ ≤ ∑ _ ∈ B, ε := by
        refine sum_le_sum fun e _ => ?_
        unfold w
        split
        · exact he.le
        · exact le_rfl
      _ = (B.card : ℝ) * ε := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr B.card_le_univ) he.le
      _ < gap x := by linarith only [scale,he]
  refine ⟨_,v.price w,?_,?_⟩
  · intro B hb C hc comp
    by_contra h
    have hcb : c C < c B := lt_of_not_ge h
    have lo : gap x ≤ c B - c C := by
      have hmin := small (B,C) (mem_product.mpr ⟨hb,hc⟩)
      simpa only [gap, ite_eq_left hcb] using hmin
    have nonneg : 0 ≤ ∑ e ∈ B, w e := sum_nonneg fun e _ => nn e
    linarith only [comp,lo,upper C,nonneg]
  · intro B hb low comp
    have free : ∑ e ∈ A, w e = 0 :=
      sum_eq_zero fun e h => ite_eq_left h
    by_contra bad
    have out : ¬ B ⊆ A := fun sub => bad (eq_of_subset_of_card_le sub (v.card_eq ha hb).le)
    obtain ⟨e,he'⟩ := sdiff_nonempty.mpr out
    obtain ⟨eb,ea⟩ := mem_sdiff.mp he'
    have fee : 0 < w e := by simpa only [w, ite_eq_right ea] using he
    have pay : 0 < ∑ e ∈ B, w e :=
      sum_pos' (fun j _ => nn j) ⟨e,eb,fee⟩
    linarith only [comp,low,free,pay]

end EF.LP
end
