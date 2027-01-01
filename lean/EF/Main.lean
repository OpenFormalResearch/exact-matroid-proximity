module
public import EF.Core
public import EF.Matroid
public import Mathlib.Basic.Real.Basic

@[expose] public section

open Finset
namespace EF
universe u v w z
variable {α : Type u} [DecidableEq α]
variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : Matroid α} {A B : Finset α}
variable {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
variable {X : ι → Finset α} {Y : κ → Finset α}

/-- In an additive cell the cost of the entering set is at most that of
the departing set, since the common part cancels. -/
theorem cost_cancel {P Q : Finset α} (w : α → Γ)
    (dp : Disjoint P B) (qb : Q ⊆ B)
    (price : ∑ e ∈ (B \ Q) ∪ P, w e ≤ ∑ e ∈ B, w e) :
    ∑ e ∈ P, w e ≤ ∑ e ∈ Q, w e := by
  rw [sum_union (dp.symm.mono_left sdiff_subset)] at price
  exact le_of_add_le_add_left (price.trans_eq (sum_sdiff (f := w) qb).symm)

/-- Additive version for genuine Mathlib matroids. Row and column parts
partition the two differences. The two bases may overlap. -/
theorem modularFlow [Finite α] (w : α → Γ)
    (ha : M.IsBase ↑A) (hb : M.IsBase ↑B)
    (opt : ∀ C : Finset α, M.IsBase ↑C → ∑ e ∈ A, w e ≤ ∑ e ∈ C, w e)
    (px : Parts (A \ B) X) (py : Parts (B \ A) Y) :
    ∃ (P Q : ι → κ → Finset α) (f : ι → κ → ℕ),
      (∀ i j, P i j ⊆ X i ∧ Q i j ⊆ Y j ∧ (P i j).card = f i j ∧
        (Q i j).card = f i j ∧ M.IsBase ↑((B \ Q i j) ∪ P i j) ∧
        ∑ e ∈ P i j, w e ≤ ∑ e ∈ Q i j, w e) ∧
      (∀ i, ∑ j, f i j = (X i).card) ∧ ∀ j, ∑ i, f i j = (Y j).card := by
  obtain ⟨P,Q,f,cells,rows,cols⟩ := (modular_valued M w).exactFlow
    (mem_bases.mpr ha) (mem_bases.mpr hb) (fun C hc => opt C (mem_bases.mp hc)) px py
  refine ⟨P,Q,f,fun i j => ?_,rows,cols⟩
  have h := cells i j
  have dp : Disjoint (P i j) B := disjoint_left.mpr fun _ hp =>
    (mem_sdiff.mp (px.block_subset i (h.add_sub hp))).2
  have qb := h.drop_sub.trans ((py.block_subset j).trans sdiff_subset)
  exact ⟨h.add_sub,h.drop_sub,h.add_size,h.drop_size,mem_bases.mp h.basis,
    cost_cancel w dp qb h.price⟩

/-- Disjoint, real-weight version of the capacitated exchange-flow statement
in H29, with the extra equality of every cell capacity and its flow. -/
theorem greedyFlow [Finite α] (w : α → ℝ) (ha : M.IsBase ↑A) (hb : M.IsBase ↑B)
    (apart : Disjoint A B)
    (opt : ∀ C : Finset α, M.IsBase ↑C → ∑ e ∈ A, w e ≤ ∑ e ∈ C, w e)
    (coverX : univ.biUnion X = A) (sepX : ∀ i i', i ≠ i' → Disjoint (X i) (X i'))
    (coverY : univ.biUnion Y = B) (sepY : ∀ j j', j ≠ j' → Disjoint (Y j) (Y j')) :
    ∃ (P Q : ι → κ → Finset α) (f : ι → κ → ℕ),
      (∀ i j, P i j ⊆ X i ∧ Q i j ⊆ Y j ∧ (P i j).card = f i j ∧
        (Q i j).card = f i j ∧ M.IsBase ↑((B \ Q i j) ∪ P i j) ∧
        ∑ e ∈ P i j, w e ≤ ∑ e ∈ Q i j, w e) ∧
      (∀ i, ∑ j, f i j = (X i).card) ∧ ∀ j, ∑ i, f i j = (Y j).card := by
  apply modularFlow w ha hb opt
  · exact ⟨coverX.trans (sdiff_eq_self_of_disjoint apart).symm,sepX⟩
  · exact ⟨coverY.trans (sdiff_eq_self_of_disjoint apart.symm).symm,sepY⟩

end EF
