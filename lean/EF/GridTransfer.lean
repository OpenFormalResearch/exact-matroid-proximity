module
public import EF.GridProximity

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
universe u v z
variable {ι : Type u} [DecidableEq ι] {α : Type v} [Fintype α] [DecidableEq α]
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {l : ι → ℤ} {g : α → ι}
variable {p : ↥(family X l g) → ℝ} {e f : α}

/-- Transfer one unit at nonpositive cost. If necessary, first use
exchange to put the source into an atom missing the destination. -/
theorem transfer (m : MConvex X c) (eq : g e = g f) (ne : e ≠ f)
    (u : varies p e) (v : varies p f) :
    ∃ q, Cone p q ∧ (∀ z, marginal q z = pair e f z) ∧
      avg q (obj (family X l g) (fun C => c (point l g C))) ≤ 0 := by
  obtain ⟨A,_,pa,_,ea,_⟩ := u
  obtain ⟨_,B,_,pb,_,fb⟩ := v
  let F := family X l g
  let fee := fun C => c (point l g C)
  by_cases eb : e ∈ B.val
  · let S := insert f (B.val.erase e)
    have same : point l g S = point l g B.val := same_change l g eb fb eq
    have mem : S ∈ F := mem_family.mpr (same.symm ▸ mem_family.mp B.property)
    let R : ↥F := ⟨S,mem⟩
    refine ⟨pair B R,Swap.cone_pair pb R,fun z => ?_,?_⟩
    · rw [marginal,Swap.avg_pair]
      exact Swap.inc_swap eb fb z
    rw [Swap.avg_pair]
    change c (point l g S) - c (point l g B.val) ≤ 0
    rw [same,sub_self]
  obtain ⟨y,hy,h₁,h₂,price⟩ :=
    m.lift l g A.val A.property B.val B.property e (mem_sdiff.mpr ⟨ea,eb⟩)
  obtain ⟨yb,ya⟩ := mem_sdiff.mp hy
  let U : ↥F := ⟨insert y (A.val.erase e),h₁⟩
  let V : ↥F := ⟨insert e (B.val.erase y),h₂⟩
  have ev : e ∈ V.val := mem_insert_self _ _
  have fv : f ∉ V.val := fun h => fb (mem_erase.mp ((mem_insert.mp h).resolve_left ne.symm)).2
  let S := insert f (V.val.erase e)
  have same : point l g S = point l g V.val := same_change l g ev fv eq
  have mem : S ∈ F := mem_family.mpr (same.symm ▸ mem_family.mp V.property)
  let R : ↥F := ⟨S,mem⟩
  refine ⟨_,Swap.add_cone (Swap.cone_pair pa U) (Swap.cone_pair pb R),fun z => ?_,?_⟩
  · rw [marginal,Swap.add_avg,Swap.avg_pair,Swap.avg_pair]
    have ex : inc U.val z - inc A.val z = pair e y z := Swap.inc_swap ea ya z
    have ey : inc V.val z - inc B.val z = pair y e z := Swap.inc_swap yb eb z
    have ef : inc R.val z - inc V.val z = pair e f z := Swap.inc_swap ev fv z
    change inc U.val z - inc A.val z + (inc R.val z - inc B.val z) = pair e f z
    unfold pair at *
    linarith only [ex,ey,ef]
  rw [Swap.add_avg,Swap.avg_pair,Swap.avg_pair]
  change fee U.val - fee A.val + (c (point l g S) - fee B.val) ≤ 0
  rw [same]
  change fee U.val + fee V.val ≤ fee A.val + fee B.val at price
  change fee U.val - fee A.val + (fee V.val - fee B.val) ≤ 0
  linarith only [price]

/-- At most one slot of each label can vary at a marginal vertex. -/
theorem same_label {κ : Type z} {w : ι → κ → ℤ} {b : κ → ℝ} (m : MConvex X c)
    (h : LP.Vertex (fun C => c (point l g C)) (w ∘ g) b p)
    (u : varies p e) (v : varies p f) (eq : g e = g f) : e = f := by
  by_contra ne
  obtain ⟨q,cq,mq,lq⟩ := transfer m eq ne u v
  obtain ⟨r,cr,mr,lr⟩ := transfer m eq.symm (Ne.symm ne) v u
  have st : LP.Step p (fun C => c (point l g C)) (pair e f) :=
    ⟨q,r,cq,cr,mq,fun z => (mr z).trans (neg_sub _ _).symm,add_nonpos lq lr⟩
  have flat (i) : ∑ z, pair e f z * ((w ∘ g) z i : ℝ) = 0 := by
    simp [pair,sub_mul,sum_sub_distrib,ite_mul,eq]
  have z := h.zero st flat f
  simp [pair,Ne.symm ne] at z

end EF.Grid
end
