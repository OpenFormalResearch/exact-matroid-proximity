module
public import EF.GridAny

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
open scoped Classical
universe u v z

/-- A finite separation test expressed without a hull library. -/
theorem blend {ι : Type u} [Fintype ι] {σ : Type v} [Fintype σ]
    (x : ι → ℝ) (y : σ → ι → ℝ)
    (support : ∀ t : ι → ℝ, ∃ j, (∑ i, t i * (y j i - x i)) ≤ 0) :
    ∃ p : σ → ℝ, Prob p ∧ ∀ i, avg p (fun j => y j i) = x i := by
  by_contra no
  let v i j := y j i - x i
  have test (r : σ → ℝ) (nn : ∀ j, 0 ≤ r j) (zero : ∀ i, avg r (v i) = 0) :
      0 ≤ avg r (fun _ => -1) := by
    let S := ∑ j, r j
    obtain (z|pos) := (show 0 ≤ S from sum_nonneg fun j _ => nn j).eq_or_lt
    · rw [avg,← sum_mul,← show 0 = ∑ j, r j from z,zero_mul]
    exfalso
    apply no
    let p := fun j => S⁻¹ * r j
    refine ⟨p,⟨fun j => mul_nonneg (inv_nonneg.mpr pos.le) (nn j),?_⟩,?_⟩
    · unfold p
      rw [← mul_sum]
      exact inv_mul_cancel₀ pos.ne'
    intro i
    have e : avg r (fun j => y j i) = S * x i := by
      have h := zero i
      unfold v at h
      rw [Dual.centered,sub_eq_zero] at h
      exact h
    unfold p avg
    simp only [mul_assoc,← mul_sum]
    rw [← avg,e,← mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  obtain ⟨t,sep⟩ := Dual.farkas (fun _ => -1) v test
  obtain ⟨j,le⟩ := support t
  have s := sep j
  unfold v at s
  linarith only [le,s]

variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type z}
variable {F : Finset (Finset α)} {p q : ↥F → ℝ}
variable {w : α → δ → ℤ} {b : δ → ℝ} {c : Finset α → ℝ}

omit [Fintype α] [DecidableEq α] in
theorem sub_avg (p q f : ↥F → ℝ) :
    avg (fun A => q A - p A) f = avg q f - avg p f := by
  simp only [avg,sub_mul,sum_sub_distrib]

/-- Each support gives at most one vertex marginal. -/
theorem support_unique (h : LP.Vertex c w b p) (hq : Feas (col F w) b q)
    (sub : ∀ A, p A = 0 → q A = 0) : ∀ e, marginal q e = marginal p e := by
  have hp := h.1.1
  let d e := marginal q e - marginal p e
  have st : LP.Step p c d := by
    refine ⟨fun A => q A - p A,fun A => p A - q A,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
    · rw [sum_sub_distrib,hp.1.2,hq.1.2,sub_self]
    · intro A z
      simp [z,sub A z]
    · rw [sum_sub_distrib,hp.1.2,hq.1.2,sub_self]
    · intro A z
      simp [z,sub A z]
    · intro e
      exact sub_avg p q _
    · intro e
      exact (sub_avg q p _).trans (neg_sub _ _).symm
    rw [sub_avg,sub_avg]
    linarith
  have flat (a) : (∑ e, d e * (w e a : ℝ)) = 0 := by
    simp only [d,sub_mul,sum_sub_distrib,Distance.moment hp,Distance.moment hq,sub_self]
  exact fun e => sub_eq_zero.mp (h.zero st flat e)

end EF.Grid
end
