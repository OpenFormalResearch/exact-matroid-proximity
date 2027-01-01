module
public import EF.GridSlots

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset
open scoped Classical
universe u v z
variable {ι : Type u} [Fintype ι] {α : Type v} {δ : Type z}

def weight (w : ι → δ → ℤ) (x : ι → ℤ) (a : δ) : ℤ := ∑ i, x i * w i a

def rows (X : Set (ι → ℤ)) (w : ι → δ → ℤ) (a : δ) (t : ↥X × ↥X) : ℝ :=
  (weight w t.1.val a : ℝ) - weight w t.2.val a

/-- Rank of attainable weight differences, even for an infinite domain. -/
def rank (X : Set (ι → ℤ)) (w : ι → δ → ℤ) :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (rows X w)))

theorem rank_le [Fintype δ] (X : Set (ι → ℤ)) (w : ι → δ → ℤ) :
    rank X w ≤ Fintype.card δ := by
  obtain ⟨κ,π,inj,span,ind⟩ := exists_linearIndependent' ℝ (rows X w)
  let _ := Fintype.ofInjective π inj
  unfold rank
  rw [← span,finrank_span_eq_card ind]
  exact Fintype.card_le_of_injective π inj

variable [DecidableEq ι]

theorem moment (l : ι → ℤ) (g : α → ι) (w : ι → δ → ℤ) (A : Finset α) (a : δ) :
    weight w (point l g A) a = weight w l a + ∑ e ∈ A, w (g e) a := by
  have h := sum_fiberwise' A g (fun i => w i a)
  simp only [sum_const,nsmul_eq_mul] at h
  simp only [weight,point,counts,add_mul,sum_add_distrib,h]

theorem target (l : ι → ℤ) (g : α → ι) (w : ι → δ → ℤ) (A : Finset α) (s : δ → ℤ) :
    LP.Walk.hits (w ∘ g) (fun a => s a - weight w l a) A ↔ weight w (point l g A) = s := by
  unfold LP.Walk.hits
  rw [funext_iff]
  exact forall_congr' fun a => by rw [moment]; simp only [Function.comp_apply]; omega

variable [Fintype α] [DecidableEq α] [Fintype δ]

/-- The rank of a slot truncation cannot exceed the rank of the original
domain. Its row functions are pullbacks along the two-point projection. -/
theorem rank_lift (X : Set (ι → ℤ)) (l : ι → ℤ) (g : α → ι) (w : ι → δ → ℤ) :
    LP.effectiveRank (family X l g) (w ∘ g) ≤ rank X w := by
  let F := family X l g
  let p (A : ↥F) : ↥X := ⟨point l g A.val,mem_family.mp A.property⟩
  let f : ((↥X × ↥X) → ℝ) →ₗ[ℝ] ((↥F × ↥F) → ℝ) :=
    { toFun := fun t q => t (p q.1,p q.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eq : LP.rows F (w ∘ g) = f ∘ rows X w := by
    funext a q
    change LP.wt (w ∘ g) q.1.val a - LP.wt (w ∘ g) q.2.val a =
      (weight w (point l g q.1.val) a : ℝ) - weight w (point l g q.2.val) a
    rw [LP.weight_eq,LP.weight_eq,moment,moment]
    simp only [Int.cast_add,Function.comp_apply]
    ring
  change LP.effectiveRank F (w ∘ g) ≤ _
  unfold LP.effectiveRank rank
  rw [eq,Set.range_comp,Submodule.span_image]
  have := Module.Finite.span_of_finite ℝ (Set.finite_range (rows X w))
  exact Submodule.finrank_map_le _ _

end EF.Grid
end
