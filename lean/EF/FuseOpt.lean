module
public import EF.FuseSteps

@[expose] public section
open Finset
namespace EF.Fusion
universe u v w
variable {α : Type u} {Γ : Type v} [LinearOrder Γ] {ι : Type w} [DecidableEq ι]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
variable {d : Finset α → ι → ℕ} {C D C' D' : Finset α} {a b i j : ι}

/-- In each merged fiber take a cheapest representative, breaking ties
in favor of the smallest unmerged singleton count. -/
structure Best (𝓑 : Finset (Finset α)) (cost : Finset α → Γ)
    (d : Finset α → ι → ℕ) (a b : ι) (C : Finset α) : Prop where
  mem : C ∈ 𝓑
  cheap : ∀ H ∈ 𝓑, fuse d a b H = fuse d a b C → cost C ≤ cost H
  tie : ∀ H ∈ 𝓑, fuse d a b H = fuse d a b C → cost H = cost C → d C a ≤ d H a

theorem best (m : C ∈ 𝓑) (cost : Finset α → Γ) (d : Finset α → ι → ℕ) (a b : ι) :
    ∃ T, Best 𝓑 cost d a b T ∧ fuse d a b T = fuse d a b C ∧ cost T ≤ cost C := by
  classical
  let S := 𝓑.filter (fun H => fuse d a b H = fuse d a b C)
  have cm : C ∈ S := mem_filter.mpr ⟨m,rfl⟩
  obtain ⟨V,hv,low⟩ := exists_min_image S cost ⟨C,cm⟩
  let R := S.filter fun H => cost H = cost V
  have vm : V ∈ R := mem_filter.mpr ⟨hv,rfl⟩
  obtain ⟨T,ht,small⟩ := exists_min_image R (fun H => d H a) ⟨V,vm⟩
  obtain ⟨ts,eq⟩ := mem_filter.mp ht
  obtain ⟨tm,same⟩ := mem_filter.mp ts
  have ok (H) (hm : H ∈ 𝓑) (e : fuse d a b H = fuse d a b T) : H ∈ S :=
    mem_filter.mpr ⟨hm,e.trans same⟩
  refine ⟨T,⟨tm,?_,?_⟩,same,eq.trans_le (low C cm)⟩
  · exact fun H hm e => eq.trans_le (low H (ok H hm e))
  · exact fun H hm e p => small H (mem_filter.mpr ⟨ok H hm e,p.trans eq⟩)

variable [AddCommGroup Γ] [IsOrderedAddMonoid Γ]

/-- A pair of exchanges returning to the original merged counts cannot
change the singleton count while preserving its total. -/
theorem Best.closed (hc : Best 𝓑 cost d a b C) (hd : Best 𝓑 cost d a b D)
    (m : C' ∈ 𝓑) (n : D' ∈ 𝓑)
    (u : Step (fuse d a b C) (fuse d a b C') i i)
    (v : Step (fuse d a b D) (fuse d a b D') i i)
    (price : cost C' + cost D' ≤ cost C + cost D)
    (total : d C' a + d D' a = d C a + d D a) :
    d C' a = d C a := by
  have low := hc.cheap _ m u.same
  have low' := hd.cheap _ n v.same
  have ec : cost C' = cost C := le_antisymm
    (le_of_add_le_add_right ((add_le_add_right low' _).trans price)) low
  have ed : cost D' = cost D := le_antisymm
    (le_of_add_le_add_left ((add_le_add_left low _).trans price)) low'
  have le := hc.tie _ m u.same ec
  have le' := hd.tie _ n v.same ed
  omega

/-- An improving elementary step between canonical representatives
cannot be hidden entirely inside the fused pair. -/
theorem Best.visible (hc : Best 𝓑 cost d a b C) (hd : Best 𝓑 cost d a b D)
    (ne : a ≠ b) (ij : i ≠ j) (m : C' ∈ 𝓑) (n : D' ∈ 𝓑)
    (u : Step (d C) (d C') i j) (v : Step (d D) (d D') j i)
    (price : cost C' + cost D' ≤ cost C + cost D) :
    toIndex a b i ≠ toIndex a b j := by
  intro eq
  have cu := lift_step ne u
  have dv := lift_step ne v
  rw [eq] at cu dv
  have same := hc.closed hd m n cu dv price (u.balance v a)
  by_cases ia : i = a
  · subst i
    have := u.out ij
    omega
  by_cases ja : j = a
  · subst j
    have := u.incoming ij.symm
    omega
  exact ij (by simpa [toIndex,ia,ja] using eq)

end EF.Fusion
