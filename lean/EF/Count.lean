module
public import EF.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
open Finset
namespace EF
universe u v w
variable {α : Type u} {Γ : Type v} {ι : Type w} [DecidableEq ι]

/-- The second vector is obtained by moving a unit from i to j. -/
def Step (x x' : ι → ℕ) (i j : ι) : Prop :=
  ∀ k, x' k + (if k = i then 1 else 0) = x k + (if k = j then 1 else 0)

/-- Exchange on the group counts, witnessed by genuine family members. -/
def Projected [AddCommGroup Γ] [LinearOrder Γ]
    (𝓑 : Finset (Finset α)) (cost : Finset α → Γ) (d : Finset α → ι → ℕ) : Prop :=
  ∀ C ∈ 𝓑, ∀ D ∈ 𝓑, ∀ i, d D i < d C i →
  ∃ j, d C j < d D j ∧ ∃ C' ∈ 𝓑, ∃ D' ∈ 𝓑,
    Step (d C) (d C') i j ∧ Step (d D) (d D') j i ∧ cost C' + cost D' ≤ cost C + cost D

/-- Merge the singleton column a into column b. Column a becomes empty. -/
def fuse (d : Finset α → ι → ℕ) (a b : ι) (C : Finset α) (i : ι) : ℕ :=
  if i = a then 0 else if i = b then d C a + d C b else d C i

/-- Record the defining equation here so all later modules share its proof. -/
theorem fuse_apply (d : Finset α → ι → ℕ) (a b : ι) (C : Finset α) (i : ι) :
    fuse d a b C i = if i = a then 0 else if i = b then d C a + d C b else d C i := by
  rw [fuse]

def counts (g : α → ι) (C : Finset α) (i : ι) : ℕ :=
  (C.filter fun e => g e = i).card

end EF
