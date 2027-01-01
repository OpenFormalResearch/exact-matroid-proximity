module
public import EF.GridBox

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
open scoped Classical
universe u v z
variable {ι : Type u} [Fintype ι] {x y : ι → ℝ}

def spread (x : ι → ℝ) : ℝ := ∑ i, 2 * Int.fract (x i) * (1 - Int.fract (x i))

def plane (x y : ι → ℝ) : ℝ :=
  ∑ i, (Int.fract (x i) + (1 - 2 * Int.fract (x i)) * (y i - ⌊x i⌋))

theorem plane_self (x : ι → ℝ) : plane x x = spread x := by
  refine sum_congr rfl fun i _ => ?_
  unfold Int.fract
  ring

omit [Fintype ι] in
theorem Box.interval (h : Box x y) (i : ι) :
    (⌊x i⌋ : ℝ) ≤ y i ∧ y i ≤ (⌊x i⌋ : ℝ) + 1 := by
  have le : x i ≤ ((⌊x i⌋ + 1 : ℤ) : ℝ) := by
    rw [Int.cast_add,Int.cast_one]
    exact (Int.lt_floor_add_one _).le
  have hi := (h i _).2 le
  rw [Int.cast_add,Int.cast_one] at hi
  exact ⟨(h i _).1 (Int.floor_le _),hi⟩

theorem Box.major (h : Box x y) : (∑ i, |x i - y i|) ≤ plane x y := by
  refine sum_le_sum fun i _ => ?_
  obtain ⟨lo,hi⟩ := h.interval i
  let f := Int.fract (x i)
  have z : 0 ≤ f := Int.fract_nonneg _
  have o : f ≤ 1 := (Int.fract_lt_one _).le
  have ident : f + ⌊x i⌋ = x i := Int.fract_add_floor _
  change |x i - y i| ≤ f + (1-2*f)*(y i - ⌊x i⌋)
  rw [abs_le]
  constructor
  · linarith only [ident,mul_nonneg z (sub_nonneg.mpr hi)]
  linarith only [ident,mul_nonneg (sub_nonneg.mpr o) (sub_nonneg.mpr lo)]

theorem Box.coarse (h : Box x y) : (∑ i, |x i - y i|) ≤ (Fintype.card ι : ℝ) := by
  have le (i) (_ : i ∈ univ) : |x i - y i| ≤ 1 := by
    obtain ⟨lo,hi⟩ := h.interval i
    rw [abs_le]
    constructor <;> linarith only [lo,hi,Int.floor_le (x i),Int.lt_floor_add_one (x i)]
  simpa only [sum_const,nsmul_eq_mul,card_univ,mul_one] using (sum_le_sum le)

variable [DecidableEq ι] {α : Type v} [Fintype α] [DecidableEq α]
variable {F : Finset (Finset α)} {l : ι → ℤ} {g : α → ι}
variable {p : ↥F → ℝ} {δ : Type z} {w : α → δ → ℤ} {b : δ → ℝ}
variable {c : Finset α → ℝ}

/-- A vertex of the original optimum set can be selected in the unit
box, minimizing the affine majorant of distance to the given mean. -/
theorem boxed_vertex (h : Optimal (col F w) (obj F c) b p)
    (single : ∀ e f, varies p e → varies p f → g e = g f → e = f)
    (e : mean l g p = x) :
    ∃ q : ↥F → ℝ, LP.Vertex c w b q ∧ Box x (mean l g q) ∧
      (∑ i, |x i - mean l g q i|) ≤ spread x := by
  let S := univ.filter (varies p)
  let phi : (↥F → ℝ) → ℝ := fun q => -plane x (mean l g q)
  have cont : Continuous phi := by
    unfold phi plane mean
    exact (continuous_finsetSum _ fun i _ => continuous_const.add
      (continuous_const.mul ((avg_continuous _).sub continuous_const))).neg
  have aff (q r z : ↥F → ℝ) (hq : Prob q) (hr : Prob r) (hz : Prob z)
      (mid : ∀ e, marginal q e + marginal r e = 2 * marginal z e) :
      phi q + phi r = 2 * phi z := by
    unfold phi plane
    rw [← neg_add,mul_neg,← sum_add_distrib,mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have u := mean_mid hz hq hr mid l g i
    linarith only [congrArg (fun z => (1 - 2*Int.fract (x i))*z) u]
  obtain ⟨q,vq,fq,cmp⟩ := Face.vertex h (S := S)
    (fun e u => mem_filter.mpr ⟨mem_univ e,u⟩) phi cont aff
  have box := fixed_box h.1.1 vq.1.1.1 l
    (fun a n => fq a (fun ha => n (mem_filter.mp ha).2)) single
  unfold phi at cmp
  rw [e] at box cmp
  rw [plane_self] at cmp
  exact ⟨q,vq,box,box.major.trans (neg_le_neg_iff.mp cmp)⟩

end EF.Grid
end
