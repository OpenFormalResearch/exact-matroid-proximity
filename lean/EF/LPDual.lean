module
public import EF.LPDualElim

/-!
# Supporting prices for an optimal finite distribution

Centering the moments and the objective turns optimality into the
nonnegative multiplier test. One price vector then works for all
optimal distributions on the given fibre. The proof needs no
interior-point or full-rank hypothesis.
-/
@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
open scoped Classical
universe u v

namespace Dual
variable {τ : Type u} {δ : Type v} [Fintype τ]
    {v : τ → δ → ℝ} {c : τ → ℝ} {b : δ → ℝ} {p q : τ → ℝ}

theorem centered (r g : τ → ℝ) (d : ℝ) :
    avg r (fun i ↦ g i - d) = avg r g - (∑ i, r i)*d := by
  simp only [avg,mul_sub,sum_sub_distrib,sum_mul]

/-- Add the nonnegative row to p before normalizing, so even the
identically zero row is covered by the same argument. -/
theorem multiplier (h : Optimal v c b p) (r : τ → ℝ) (nn : ∀ i, 0 ≤ r i)
    (bal : ∀ a, avg r (fun i ↦ v i a - b a) = 0) :
    0 ≤ avg r (fun i ↦ c i - avg p c) := by
  let S := 1 + ∑ i, r i
  have sp : 0 < S := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ ↦ nn i)
  let q := fun i ↦ (p i + r i)/S
  have scale (i : τ) : S * q i = p i + r i := mul_div_cancel₀ _ sp.ne'
  have norm (g : τ → ℝ) : S * avg q g = avg p g + avg r g := by
    rw [avg,avg,avg,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc,scale,add_mul]
  have total : ∑ i, q i = 1 := by
    apply mul_left_cancel₀ sp.ne'
    rw [mul_sum,mul_one]
    calc
      _ = ∑ i, (p i + r i) := sum_congr rfl fun i _ ↦ scale i
      _ = S := by rw [sum_add_distrib,h.1.1.2]
  have feasible : Feas v b q := by
    refine ⟨⟨fun i ↦ div_nonneg (add_nonneg (h.1.1.1 i) (nn i)) sp.le,total⟩,fun a ↦ ?_⟩
    have e := bal a
    rw [centered r (fun i ↦ v i a)] at e
    apply mul_left_cancel₀ sp.ne'
    rw [norm,h.1.2 a,sub_eq_zero.mp e]
    unfold S
    ring
  have cheap := mul_le_mul_of_nonneg_left (h.2 q feasible) sp.le
  rw [norm] at cheap
  unfold S at cheap
  rw [centered]
  linarith only [cheap]

theorem support_zero (p g : τ → ℝ) (pn : ∀ i, 0 ≤ p i) (gn : ∀ i, 0 ≤ g i) :
    avg p g = 0 ↔ ∀ i, 0 < p i → g i = 0 := by
  constructor
  · intro zero i hi
    have nn (j : τ) (_ : j ∈ univ) : 0 ≤ p j * g j := mul_nonneg (pn j) (gn j)
    exact (mul_eq_zero_iff_left hi.ne').mp
      ((sum_eq_zero_iff_of_nonneg nn).mp zero i (mem_univ i))
  intro van
  refine sum_eq_zero fun i _ ↦ ?_
  rcases (pn i).eq_or_lt with h | h
  · rw [← h,zero_mul]
  rw [van i h,mul_zero]

variable [Fintype δ]

theorem adjusted_mean (hq : Feas v b q) (t : δ → ℝ) (c : τ → ℝ) :
    avg q (fun i ↦ c i + ∑ a, t a * v i a) = avg q c + ∑ a, t a * b a := by
  unfold avg
  simp only [mul_add,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← hq.2 a,avg,mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

end Dual

variable {τ : Type u} {δ : Type v} [Fintype τ] [Fintype δ]
    {v : τ → δ → ℝ} {c : τ → ℝ} {b : δ → ℝ} {p : τ → ℝ}

/-- A common supporting price vector and complementary slackness on
the entire fibre, including distributions other than the one given. -/
theorem Optimal.dual_common (h : Optimal v c b p) :
    ∃ t : δ → ℝ,
      (∀ i, avg p c + ∑ a, t a * b a ≤ c i + ∑ a, t a * v i a) ∧
      ∀ q, Feas v b q → (Optimal v c b q ↔
        ∀ i, 0 < q i → c i + ∑ a, t a * v i a = avg p c + ∑ a, t a * b a) := by
  obtain ⟨t,price⟩ := Dual.farkas (fun i ↦ c i - avg p c)
    (fun a i ↦ v i a - b a) (Dual.multiplier h)
  let u := avg p c + ∑ a, t a * b a
  let g := fun i ↦ c i + ∑ a, t a * v i a
  have lower (i : τ) : u ≤ g i := by
    have bound := price i
    simp only [mul_sub,sum_sub_distrib] at bound
    unfold u g
    linarith only [bound]
  refine ⟨t,lower,fun q hq ↦ ?_⟩
  have eq : Optimal v c b q ↔ avg q c = avg p c := by
    constructor
    · exact fun opt ↦ le_antisymm (opt.2 p h.1) (h.2 q hq)
    intro same
    exact ⟨hq,fun r hr ↦ same.trans_le (h.2 r hr)⟩
  have zero : avg q (fun i ↦ g i - u) = avg q c - avg p c := by
    rw [Dual.centered,hq.1.2,one_mul]
    unfold g u
    rw [Dual.adjusted_mean hq]
    ring
  rw [eq,← sub_eq_zero,← zero,
    Dual.support_zero _ _ hq.1.1 (fun i ↦ sub_nonneg.mpr (lower i))]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ sub_eq_zero

/-- Every positive-mass sample minimizes the same adjusted objective. -/
theorem Optimal.dual (h : Optimal v c b p) :
    ∃ t : δ → ℝ, ∀ i, 0 < p i → ∀ j,
      c i + (∑ a, t a * v i a) ≤ c j + ∑ a, t a * v j a := by
  obtain ⟨t,lower,all⟩ := h.dual_common
  exact ⟨t,fun i hi j ↦ ((all p h.1).mp h i hi).trans_le (lower j)⟩

end EF.LP
end
