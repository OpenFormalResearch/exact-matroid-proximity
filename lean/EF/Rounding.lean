module
public import EF.Push
public import EF.Support

@[expose] public section
open Finset
namespace EF
open Measure
universe u w z
variable {α : Type u} {ι : Type w} [Fintype ι] [DecidableEq ι]
variable {β : Type z} [Fintype β] {𝓑 : Finset (Finset α)}
variable {cost : Finset α → ℝ} {d : Finset α → ι → ℕ}

/-- Real-weighted rounding through a projected exchange property. -/
theorem Projected.weighted (pr : Projected 𝓑 cost d)
    (C : β → Finset α) (hc : ∀ t, C t ∈ 𝓑)
    (p : β → ℝ) (nn : ∀ t, 0 ≤ p t) (unit : ∑ t, p t = 1)
    (q : ι → ℕ) (means : ∀ i, ∑ t, p t * (d (C t) i : ℝ) = (q i : ℝ)) :
    ∃ D ∈ 𝓑, d D = q ∧ cost D ≤ ∑ t, p t * cost (C t) := by
  classical
  let g : β → ↥𝓑 := fun t => ⟨C t,hc t⟩
  let w := pool g p
  let r := fun t : ↥𝓑 => d t.val
  let c := fun t : ↥𝓑 => cost t.val
  let b := ∑ t, p t * cost (C t)
  have fit : Fit r c q b w := by
    refine ⟨pool_nonneg g nn,(pool_total g p).trans unit,?_,?_⟩
    · intro i
      exact (pooled g p (fun t => (r t i : ℝ))).trans (means i)
    exact (pooled g p c).le
  obtain ⟨y,fy,good⟩ := fit.clean (by
    intro a e i lt
    obtain ⟨j,back,R,hr,S,hs,u,v,price⟩ := pr a.val a.property e.val e.property i lt
    exact ⟨j,back,⟨R,hr⟩,⟨S,hs⟩,u,v,price⟩)
  obtain ⟨t,pos,cheap⟩ := fy.cheap
  exact ⟨t.val,t.property,good t pos,cheap⟩

/-- Integer group counts in an arbitrary finite real distribution can be
realized by one base at no greater than the expected valuation. -/
theorem Valued.round [DecidableEq α] (val : Valued 𝓑 cost) (g : α → ι)
    (C : β → Finset α) (hc : ∀ t, C t ∈ 𝓑)
    (p : β → ℝ) (nn : ∀ t, 0 ≤ p t) (unit : ∑ t, p t = 1)
    (q : ι → ℕ)
    (means : ∀ i, ∑ t, p t * ((C t).filter fun e => g e = i).card = (q i : ℝ)) :
    ∃ D ∈ 𝓑, (∀ i, (D.filter fun e => g e = i).card = q i) ∧
      cost D ≤ ∑ t, p t * cost (C t) := by
  obtain ⟨D,m,eq,price⟩ := (val.projected g).weighted C hc p nn unit q means
  exact ⟨D,m,congrFun eq,price⟩

end EF
