module
public import EF.LPDefs
@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u
variable {α : Type u} [DecidableEq α] {𝓑 : Finset (Finset α)}
def Cone (p q : ↥𝓑 → ℝ) : Prop :=
  (∑ C, q C) = 0 ∧ ∀ C, p C = 0 → 0 ≤ q C
def Step (p : ↥𝓑 → ℝ) (c : Finset α → ℝ) (d : α → ℝ) : Prop :=
  ∃ q r : ↥𝓑 → ℝ, Cone p q ∧ Cone p r ∧
    (∀ e, marginal q e = d e) ∧ (∀ e, marginal r e = -d e) ∧
    avg q (obj 𝓑 c) + avg r (obj 𝓑 c) ≤ 0
def pair (e f j : α) : ℝ := (if j = f then 1 else 0) - (if j = e then 1 else 0)
end EF.LP
