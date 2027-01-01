module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Sum

/-! Expand every supply, demand, and cell capacity into labelled units.
Each cell unit has two copies in the bipartite graph. -/
@[expose] public section
namespace EF.Flow
open Finset
open scoped Classical
universe u v
variable {ι : Type u} {κ : Type v}

abbrev Copy (a : ι → ℕ) := Σ i, Fin (a i)

def copies (a : ι → ℕ) (I : Finset ι) : Finset (Copy a) :=
  I.sigma fun i ↦ (univ : Finset (Fin (a i)))

theorem mem_copies {a : ι → ℕ} {I : Finset ι} {x : Copy a} :
    x ∈ copies a I ↔ x.1 ∈ I := by
  simp [copies]

theorem card_copies (a : ι → ℕ) (I : Finset ι) :
    (copies a I).card = ∑ i ∈ I, a i := by
  simp [copies,card_sigma]

theorem card_copy [Fintype ι] (a : ι → ℕ) : Fintype.card (Copy a) = ∑ i, a i := by
  simp [Copy,Fintype.card_sigma]

theorem within [DecidableEq ι] {a : ι → ℕ} (X : Finset (Copy a)) :
    X.card ≤ ∑ i ∈ X.image Sigma.fst, a i := by
  rw [← card_copies]
  exact card_le_card fun _ hx ↦ mem_copies.mpr (mem_image_of_mem _ hx)

abbrev Arc (r : ι → κ → ℕ) := Copy (fun p : ι × κ ↦ r p.1 p.2)

def rectangle (r : ι → κ → ℕ) (I : Finset ι) (J : Finset κ) : Finset (Arc r) :=
  copies (fun p ↦ r p.1 p.2) (I ×ˢ J)

theorem mem_rectangle {r : ι → κ → ℕ} {I : Finset ι} {J : Finset κ} {x : Arc r} :
    x ∈ rectangle r I J ↔ x.1.1 ∈ I ∧ x.1.2 ∈ J := by
  rw [rectangle,mem_copies,mem_product]

theorem card_rectangle (r : ι → κ → ℕ) (I : Finset ι) (J : Finset κ) :
    (rectangle r I J).card = ∑ i ∈ I, ∑ j ∈ J, r i j := by
  rw [rectangle,card_copies,sum_product]

abbrev Left (a : ι → ℕ) (r : ι → κ → ℕ) := Copy a ⊕ Arc r
abbrev Right (b : κ → ℕ) (r : ι → κ → ℕ) := Arc r ⊕ Copy b

variable {a : ι → ℕ} {b : κ → ℕ} {r : ι → κ → ℕ}

/-- A row unit may use any capacity unit in its row. A capacity unit
either matches its other copy or is routed to its column. -/
def adjacency : Left a r → Right b r → Prop
  | .inl x, .inl e => x.1 = e.1.1
  | .inl _, .inr _ => False
  | .inr d, .inl e => d = e
  | .inr d, .inr y => d.1.2 = y.1

variable [Fintype ι] [Fintype κ]

noncomputable def nbr (b : κ → ℕ) (x : Left a r) : Finset (Right b r) :=
  univ.filter (adjacency x)

theorem mem_nbr {x : Left a r} {y : Right b r} : y ∈ nbr b x ↔ adjacency x y := by
  simp [nbr]

end EF.Flow
