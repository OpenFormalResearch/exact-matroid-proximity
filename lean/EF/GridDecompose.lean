module
public import EF.GridHull

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
open scoped Classical
universe u v z
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
variable {α : Type v} [Fintype α] [DecidableEq α]
variable {F : Finset (Finset α)} {l : ι → ℤ} {g : α → ι}
variable {p : ↥F → ℝ} {δ : Type z} {w : α → δ → ℤ} {b : δ → ℝ}
variable {c : Finset α → ℝ}

theorem linear_side (h : Optimal (col F w) (obj F c) b p)
    (single : ∀ e f, varies p e → varies p f → g e = g f → e = f)
    (e : mean l g p = x) (t : ι → ℝ) :
    ∃ q : ↥F → ℝ, LP.Vertex c w b q ∧ Box x (mean l g q) ∧
      (∑ i, t i * (mean l g q i - x i)) ≤ 0 := by
  let S := univ.filter (varies p)
  let phi : (↥F → ℝ) → ℝ := fun q => -∑ i, t i * (mean l g q i - x i)
  have cont : Continuous phi := by
    unfold phi mean
    exact (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((avg_continuous _).sub continuous_const)).neg
  have aff (q r z : ↥F → ℝ) (hq : Prob q) (hr : Prob r) (hz : Prob z)
      (mid : ∀ e, marginal q e + marginal r e = 2 * marginal z e) :
      phi q + phi r = 2 * phi z := by
    unfold phi
    rw [← neg_add,mul_neg,← sum_add_distrib,mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have u := mean_mid hz hq hr mid l g i
    linarith only [congrArg (fun z => t i*z) u]
  obtain ⟨q,vq,fq,cmp⟩ := Face.vertex h (S := S)
    (fun e u => mem_filter.mpr ⟨mem_univ e,u⟩) phi cont aff
  have box := fixed_box h.1.1 vq.1.1.1 l
    (fun a n => fq a (fun ha => n (mem_filter.mp ha).2)) single
  unfold phi at cmp
  rw [e] at box cmp
  exact ⟨q,vq,box,by simpa using neg_le_neg_iff.mp cmp⟩

/-- The pinned mean is a finite convex combination of optimal vertices
which project into its rounding box. Use probability supports as a finite
index set and recover the coefficients by finite separation. -/
theorem decompose (h : Optimal (col F w) (obj F c) b p)
    (single : ∀ e f, varies p e → varies p f → g e = g f → e = f)
    (e : mean l g p = x) :
    ∃ (σ : Type v) (_ : Fintype σ) (a : σ → ℝ) (q : σ → ↥F → ℝ),
      Prob a ∧ (∀ j, LP.Vertex c w b (q j) ∧ Box x (mean l g (q j))) ∧
      ∀ i, avg a (fun j => mean l g (q j) i) = x i := by
  let supp := fun r : ↥F → ℝ => univ.filter (fun A => r A ≠ 0)
  let W (S : Finset ↥F) := ∃ r, LP.Vertex c w b r ∧ Box x (mean l g r) ∧ supp r = S
  let σ := {S : Finset ↥F // W S}
  let _ : Fintype σ := inferInstanceAs (Fintype {S : Finset ↥F // W S})
  have witnesses : ∀ j : σ, ∃ r,
      LP.Vertex c w b r ∧ Box x (mean l g r) ∧ supp r = j.val := fun j => j.property
  choose q vertex box support using witnesses
  have test (t : ι → ℝ) : ∃ j : σ, ∑ i, t i * (mean l g (q j) i - x i) ≤ 0 := by
    obtain ⟨r,vr,br,lt⟩ := linear_side h single e t
    let j : σ := ⟨supp r,r,vr,br,rfl⟩
    have sub (A) (z : r A = 0) : q j A = 0 := by
      by_contra nz
      have m : A ∈ supp (q j) := mem_filter.mpr ⟨mem_univ _,nz⟩
      rw [support] at m
      exact (mem_filter.mp (show A ∈ supp r from m)).2 z
    have eq : mean l g (q j) = mean l g r := by
      funext i
      rw [mean_eq (vertex j).1.1.1,mean_eq vr.1.1.1]
      exact congrArg (_ + ·) (sum_congr rfl (fun a _ => support_unique vr (vertex j).1.1 sub a))
    exact ⟨j,by rwa [eq]⟩
  obtain ⟨a,pa,fit⟩ := blend x (fun j => mean l g (q j)) test
  exact ⟨σ,inferInstance,a,q,pa,fun j => ⟨vertex j,box j⟩,fit⟩

end EF.Grid
end
