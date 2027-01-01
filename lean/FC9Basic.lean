module
public import EF.GridLocal
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
noncomputable section
namespace X09
open EF.Grid
universe u v
variable {ι : Type u} {δ : Type v}

/-- Real coordinates of a lattice point. -/
def gridReal (x : ι → ℤ) : ι → ℝ := fun i => (x i : ℝ)

variable [Fintype ι]

/-- Feasibility and optimality on the integer fibre, both explicit. -/
def gridOpt (X : Set (ι → ℤ)) (c : (ι → ℤ) → ℝ)
    (w : ι → δ → ℤ) (s : δ → ℤ) : Set (ι → ℤ) :=
  {x | x ∈ X ∧ weight w x = s ∧ Best X c w s x}

/-- Convex hull in the original count coordinates. -/
def gridHull (X : Set (ι → ℤ)) (c : (ι → ℤ) → ℝ)
    (w : ι → δ → ℤ) (s : δ → ℤ) : Set (ι → ℝ) :=
  convexHull ℝ (gridReal '' gridOpt X c w s)

theorem gridOpt_mem_hull {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ}
    {w : ι → δ → ℤ} {s : δ → ℤ} {x : ι → ℤ} (h : x ∈ gridOpt X c w s) :
    gridReal x ∈ gridHull X c w s :=
  subset_convexHull ℝ _ ⟨x,h,rfl⟩

end X09
end
