module
public import EF.GridSensitivity

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
universe u v z
variable {ι : Type u} [Fintype ι] {δ : Type z}

/-- A feasible mean and cost, witnessed by a finite probability law on
the integer domain. Equal sample points and zero masses are allowed. -/
def Law (X : Set (ι → ℤ)) (c : (ι → ℤ) → ℝ) (w : ι → δ → ℤ)
    (b : δ → ℝ) (x : ι → ℝ) (a : ℝ) : Prop :=
  ∃ (σ : Type u) (_ : Fintype σ) (z : σ → ι → ℤ) (p : σ → ℝ),
    (∀ j, z j ∈ X) ∧ Prob p ∧
    (∀ k, avg p (fun j => (weight w (z j) k : ℝ)) = b k) ∧
    (∀ i, avg p (fun j => (z j i : ℝ)) = x i) ∧ avg p (fun j => c (z j)) = a

/-- Extremality of the mean among optimal means, with a finite witness
attaining the optimal value. No extremality of the law is required. -/
def Vertex (X : Set (ι → ℤ)) (c : (ι → ℤ) → ℝ) (w : ι → δ → ℤ)
    (b : δ → ℝ) (x : ι → ℝ) : Prop :=
  ∃ a, Law X c w b x a ∧
    (∀ y d, Law X c w b y d → a ≤ d) ∧
    ∀ y z, Law X c w b y a → Law X c w b z a →
      (∀ i, y i + z i = 2 * x i) → ∀ i, y i = x i

variable [DecidableEq ι] {α : Type v} {F : Finset (Finset α)}
variable {p q r : ↥F → ℝ} {l : ι → ℤ} {g : α → ι} {w : ι → δ → ℤ} {b : δ → ℝ}

def mean (l : ι → ℤ) (g : α → ι) (p : ↥F → ℝ) (i : ι) : ℝ :=
  avg p (fun A => (point l g A.val i : ℝ))

def shifted (l : ι → ℤ) (w : ι → δ → ℤ) (b : δ → ℝ) (k : δ) :=
  b k - (weight w l k : ℝ)

theorem feasible_iff (hp : Prob p) :
    Feas (col F (w ∘ g)) (shifted l w b) p ↔
      ∀ k, avg p (fun A => (weight w (point l g A.val) k : ℝ)) = b k := by
  have h (k) : avg p (fun A => (weight w (point l g A.val) k : ℝ)) =
      (weight w l k : ℝ) + avg p (fun A => col F (w ∘ g) A k) := by
    simp only [avg,moment,Int.cast_add,mul_add,sum_add_distrib,← sum_mul,hp.2,one_mul,
      col,weight_eq,Function.comp_apply]
  rw [Feas,and_iff_right hp]
  exact forall_congr' fun k => by rw [h,shifted]; constructor <;> intro e <;> linarith only [e]

variable [Fintype α] [DecidableEq α]

omit [Fintype ι] in
theorem counter (g : α → ι) (A : Finset α) (i : ι) :
    (∑ e ∈ univ.filter (fun e => g e = i), inc A e) = (counts g A i : ℝ) := by
  unfold inc counts
  rw [sum_boole]
  have eq : (univ.filter (fun e => g e = i)).filter (fun e => e ∈ A) =
      A.filter (fun e => g e = i) := by
    ext e
    simp [and_comm]
  rw [eq]

omit [Fintype ι] in
theorem mean_eq (hp : Prob p) (l : ι → ℤ) (g : α → ι) (i : ι) :
    mean l g p i = (l i : ℝ) + ∑ e ∈ univ.filter (fun e => g e = i), marginal p e := by
  simp only [mean,avg,point,Int.cast_add,Int.cast_natCast,mul_add,sum_add_distrib,← sum_mul,
    hp.2,one_mul,marginal]
  rw [sum_comm (s := univ.filter (fun e => g e = i))]
  simp only [← mul_sum,counter]

omit [Fintype ι] in
theorem mean_mid (hp : Prob p) (hq : Prob q) (hr : Prob r)
    (eq : ∀ e, marginal q e + marginal r e = 2 * marginal p e)
    (l : ι → ℤ) (g : α → ι) (i : ι) :
    mean l g q i + mean l g r i = 2 * mean l g p i := by
  rw [mean_eq hp,mean_eq hq,mean_eq hr,add_add_add_comm,← sum_add_distrib]
  simp only [eq,← mul_sum]
  ring

theorem mean_contraction (hp : Prob p) (l : ι → ℤ) (g : α → ι) (B : Finset α) :
    err (mean l g p) (point l g B) ≤ ∑ e, |marginal p e - inc B e| := by
  rw [← sum_fiberwise univ g (fun e => |marginal p e - inc B e|)]
  refine sum_le_sum fun i _ => ?_
  rw [mean_eq hp,point,Int.cast_add,Int.cast_natCast,add_sub_add_left_eq_sub,← counter,
    ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end EF.Grid
end
