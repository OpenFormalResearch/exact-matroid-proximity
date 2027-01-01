module
public import EF.Measure
public import EF.Matroid
@[expose] public section
noncomputable section
namespace EF.LP
open Finset
open EF.Measure
universe u v w
variable {α : Type u} [DecidableEq α] {δ : Type v}
variable {τ : Type w} [Fintype τ]
def Prob (p : τ → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1
def inc (B : Finset α) (e : α) : ℝ := if e ∈ B then 1 else 0
def marginal {𝓑 : Finset (Finset α)} (p : ↥𝓑 → ℝ) (e : α) : ℝ :=
  avg p (fun C => inc C.val e)
def wt (w : α → δ → ℤ) (C : Finset α) (a : δ) : ℝ := ∑ e ∈ C, (w e a : ℝ)
def Feas (v : τ → δ → ℝ) (b : δ → ℝ) (p : τ → ℝ) : Prop :=
  Prob p ∧ ∀ a, avg p (fun i => v i a) = b a
def Optimal (v : τ → δ → ℝ) (c : τ → ℝ) (b : δ → ℝ) (p : τ → ℝ) : Prop :=
  Feas v b p ∧ ∀ q, Feas v b q → avg p c ≤ avg q c
variable {𝓑 : Finset (Finset α)}
def col (𝓑 : Finset (Finset α)) (w : α → δ → ℤ) (C : ↥𝓑) : δ → ℝ := wt w C.val
def obj (𝓑 : Finset (Finset α)) (c : Finset α → ℝ) (C : ↥𝓑) : ℝ := c C.val

def Vertex (c : Finset α → ℝ) (w : α → δ → ℤ) (b : δ → ℝ) (p : ↥𝓑 → ℝ) : Prop :=
  Optimal (col 𝓑 w) (obj 𝓑 c) b p ∧
  ∀ q r : ↥𝓑 → ℝ, Optimal (col 𝓑 w) (obj 𝓑 c) b q →
    Optimal (col 𝓑 w) (obj 𝓑 c) b r →
    (∀ e, marginal q e + marginal r e = 2 * marginal p e) →
    ∀ e, marginal q e = marginal p e

def varies (p : ↥𝓑 → ℝ) (e : α) : Prop :=
  ∃ C D : ↥𝓑, 0 < p C ∧ 0 < p D ∧ e ∈ C.val ∧ e ∉ D.val

end EF.LP
