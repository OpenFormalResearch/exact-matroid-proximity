module
public import EF.Linear
public import EF.SharpDistance

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [DecidableEq α] {δ : Type v}
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

namespace Distance

theorem expected (hp : Prob p) (e : α) :
    ∑ A, p A * |marginal p e - inc A.val e| ≤ 1/2 := by
  let x := marginal p e
  obtain ⟨lo,hi⟩ := box hp e
  have ident (A : ↥𝓑) :
      p A * |marginal p e - inc A.val e| =
        p A * x + (1-2*x) * (p A * inc A.val e) := by
    unfold x
    by_cases h : e ∈ A.val
    · rw [inc,ite_eq_left h,abs_of_nonpos (sub_nonpos.mpr hi)]
      ring
    rw [inc,ite_eq_right h,sub_zero,abs_of_nonneg lo]
    ring
  simp_rw [ident]
  rw [sum_add_distrib,← sum_mul,hp.2,← mul_sum]
  change 1 * x + (1-2*x)*x ≤ 1/2
  nlinarith [sq_nonneg (x-1/2)]

variable [Fintype α]
theorem average_bound (hp : Prob p) (S : Finset α) (cover : ∀ e, varies p e → e ∈ S) :
    (∑ A, p A * ∑ e, |marginal p e - inc A.val e|) ≤ (S.card : ℝ) * (1/2) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have off : ∀ e ∈ (univ : Finset α), e ∉ S →
      ∑ A, p A * |marginal p e - inc A.val e| = 0 := by
    intro e _ out
    apply sum_eq_zero
    intro A _
    rcases (hp.1 A).eq_or_lt with z|pos
    · rw [← z,zero_mul]
    rw [constant hp pos (fun h => out (cover e h)),sub_self,abs_zero,mul_zero]
  rw [← sum_subset (subset_univ S) off]
  exact (sum_le_sum (fun e _ => expected hp e)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

omit [Fintype α] [DecidableEq α] in
theorem pick (hp : Prob p) (f : ↥𝓑 → ℝ) (t : ℝ)
    (bound : ∑ A, p A * f A ≤ t) : ∃ A, 0 < p A ∧ f A ≤ t := by
  have fit : Fit (fun (_ : ↥𝓑) (_ : Empty) => 0) f (fun _ => 0) t p :=
    ⟨hp.1,hp.2,fun i => i.elim,bound⟩
  exact fit.cheap

end Distance

variable [Fintype α]
namespace Distance

omit [DecidableEq α] in
theorem centered (w : α → δ → ℤ) (a : δ) (D : ℕ)
    (diam : ∀ e f, |w e a - w f a| ≤ (D : ℤ)) :
    ∃ z : ℝ, ∀ e, |(w e a : ℝ) - z| ≤ (D : ℝ) / 2 := by
  by_cases ne : Nonempty α
  · obtain ⟨e,_,minim⟩ := exists_min_image univ (fun i => w i a) univ_nonempty
    refine ⟨(w e a : ℝ) + (D : ℝ) / 2, fun f => ?_⟩
    have lo : (w e a : ℝ) ≤ (w f a : ℝ) := by exact_mod_cast minim f (mem_univ f)
    have hi : (w f a : ℝ) - (w e a : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (abs_le.mp (diam f e)).2
    rw [abs_le]
    constructor <;> linarith
  exact ⟨0,fun e => (ne ⟨e⟩).elim⟩

theorem sum_zero (val : Valued 𝓑 c) (hp : Prob p) (A : ↥𝓑) :
    ∑ e, (marginal p e - inc A.val e) = 0 := by
  rw [sum_sub_distrib,sub_eq_zero,inc_sum]
  unfold marginal avg
  rw [sum_comm]
  simp_rw [← mul_sum,inc_sum,fun C : ↥𝓑 => val.card_eq C.property A.property]
  rw [← sum_mul,hp.2,one_mul]

theorem centered_error (val : Valued 𝓑 c) (hp : Feas (col 𝓑 w) b p)
    (A : ↥𝓑) (D : ℕ) (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ)) (a : δ) :
    |wt w A.val a - b a| ≤
      (∑ e, |marginal p e - inc A.val e|) * ((D : ℝ) / 2) := by
  obtain ⟨z,box⟩ := centered w a D (fun e f => diam e f a)
  have heq : b a - wt w A.val a =
      ∑ e, (marginal p e - inc A.val e) * ((w e a : ℝ) - z) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,sum_zero val hp.1 A,zero_mul,sub_zero]
    simp_rw [sub_mul]
    rw [sum_sub_distrib,moment hp,weight]
  rw [abs_sub_comm,heq,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (box e) (abs_nonneg _)

end Distance

variable [Fintype δ]

/-- Pick a positive support point by averaging the marginal distance.
A diameter bound suffices, since the signed marginal difference sums to zero. -/
theorem Vertex.sharpReference (h : Vertex c w b p) (val : Valued 𝓑 c)
    (D : ℕ) (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ)) :
    ∃ A : ↥𝓑, 0 < p A ∧
      (∑ e, |marginal p e - inc A.val e|) ≤ (Fintype.card δ : ℝ) ∧
      ∀ a, |wt w A.val a - b a| ≤
        (↑((Fintype.card δ + 1) / 2 : ℕ) : ℝ) * (D : ℝ) := by
  obtain ⟨S,size,cover⟩ := h.sparse val
  have size' : (S.card : ℝ) ≤ 2 * (Fintype.card δ : ℝ) := by exact_mod_cast size
  have avg := Distance.average_bound h.1.1.1 S cover
  have low := avg.trans (show (S.card : ℝ) * (1/2) ≤ (Fintype.card δ : ℝ) by linarith)
  obtain ⟨A,pos,dist⟩ := Distance.pick h.1.1.1 _ _ low
  refine ⟨A,pos,dist,fun a => ?_⟩
  have up : Fintype.card δ ≤ 2 * ((Fintype.card δ + 1) / 2) := by omega
  have up' : (Fintype.card δ : ℝ) ≤ 2 * (↑((Fintype.card δ + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast up
  refine (Distance.centered_error val h.1.1 A D diam a).trans ?_
  exact (mul_le_mul_of_nonneg_right (dist.trans up') (show (0 : ℝ) ≤ (D : ℝ) / 2 by positivity)
    |>.trans_eq (by ring))

end EF.LP
end
