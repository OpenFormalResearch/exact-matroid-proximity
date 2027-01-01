module
public import EF.SharpLP

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v z
variable {α : Type u} {δ : Type v} {κ : Type z}
variable {𝓑 : Finset (Finset α)} {w : α → δ → ℤ} {b : δ → ℝ}
variable {c : Finset α → ℝ} {p q : ↥𝓑 → ℝ}

/-- The rows of the matrix of all attainable weight differences. -/
def rows (𝓑 : Finset (Finset α)) (w : α → δ → ℤ) (i : δ) (T : ↥𝓑 × ↥𝓑) : ℝ :=
  wt w T.1.val i - wt w T.2.val i

/-- The effective number of equations, independent of the costs and targets. -/
def effectiveRank (𝓑 : Finset (Finset α)) (w : α → δ → ℤ) :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (rows 𝓑 w)))

def Covers (𝓑 : Finset (Finset α)) (w : α → δ → ℤ) (π : κ → δ) : Prop :=
  Submodule.span ℝ (Set.range (rows 𝓑 w ∘ π)) =
    Submodule.span ℝ (Set.range (rows 𝓑 w))

def restrictRows (w : α → δ → ℤ) (π : κ → δ) (e : α) (a : κ) := w e (π a)

variable {π : κ → δ}

theorem Covers.recover (h : Covers 𝓑 w π) (i : δ) :
    rows 𝓑 w i ∈ Submodule.span ℝ (Set.range (rows 𝓑 w ∘ π)) := by
  rw [show _ = _ from h]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem Covers.equalWeight (h : Covers 𝓑 w π) {A B : Finset α}
    (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (eq : ∀ a, (∑ e ∈ A, w e (π a)) = ∑ e ∈ B, w e (π a)) :
    ∀ i, (∑ e ∈ A, w e i) = ∑ e ∈ B, w e i := by
  intro i
  let pair : ↥𝓑 × ↥𝓑 := (⟨A,ha⟩,⟨B,hb⟩)
  have zero : rows 𝓑 w i pair = 0 := by
    refine Submodule.span_induction (p := fun v _ => v pair = 0) ?_ ?_ ?_ ?_ (h.recover i)
    · rintro _ ⟨j,rfl⟩
      change wt w A (π j) - wt w B (π j) = 0
      rw [weight_eq,weight_eq,eq j,sub_self]
    · rfl
    · intro x y _ _ a d
      rw [Pi.add_apply,a,d,add_zero]
    · intro x y _ a
      rw [Pi.smul_apply,a,smul_zero]
  change wt w A i - wt w B i = 0 at zero
  rw [weight_eq,weight_eq,sub_eq_zero] at zero
  exact_mod_cast zero

def evalRow (p : ↥𝓑 → ℝ) (A : ↥𝓑) (v : ↥𝓑 × ↥𝓑 → ℝ) : ℝ :=
  ∑ C, p C * v (C,A)

theorem eval_center (hp : Prob p) (A : ↥𝓑) (i : δ) :
    evalRow p A (rows 𝓑 w i) =
      avg p (fun C => col 𝓑 w C i) - wt w A.val i := by
  simp only [evalRow,avg,rows,col,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]

theorem Covers.feasible (h : Covers 𝓑 w π) (hp : Feas (col 𝓑 w) b p)
    (hq : Feas (col 𝓑 (restrictRows w π)) (b ∘ π) q) :
    Feas (col 𝓑 w) b q := by
  obtain ⟨A,_⟩ := hp.1.witness
  refine ⟨hq.1,?_⟩
  intro i
  have same : evalRow q A (rows 𝓑 w i) = evalRow p A (rows 𝓑 w i) := by
    refine Submodule.span_induction (p := fun v _ => evalRow q A v = evalRow p A v)
      ?_ ?_ ?_ ?_ (h.recover i)
    · rintro _ ⟨j,rfl⟩
      rw [Function.comp_apply,eval_center hq.1,eval_center hp.1,hp.2]
      have e : avg q (fun C => col 𝓑 w C (π j)) = b (π j) := hq.2 j
      rw [e]
    · simp [evalRow]
    · intro x y _ _ a d
      simp only [evalRow,Pi.add_apply,mul_add,sum_add_distrib] at *
      rw [a,d]
    · intro x y _ a
      simp only [evalRow,Pi.smul_apply,smul_eq_mul] at *
      simp_rw [← mul_assoc,mul_comm _ x,mul_assoc x,← mul_sum,a]
  rw [eval_center hq.1,eval_center hp.1,hp.2] at same
  linarith only [same]

theorem forward (π : κ → δ) (hp : Feas (col 𝓑 w) b p) :
    Feas (col 𝓑 (restrictRows w π)) (b ∘ π) p := ⟨hp.1,fun a => hp.2 (π a)⟩

theorem Covers.vertex [DecidableEq α] (h : Covers 𝓑 w π)
    (hp : Vertex c w b p) : Vertex c (restrictRows w π) (b ∘ π) p := by
  have orig (q) (hq : Optimal (col 𝓑 (restrictRows w π)) (obj 𝓑 c) (b ∘ π) q) :
      Optimal (col 𝓑 w) (obj 𝓑 c) b q :=
    ⟨h.feasible hp.1.1 hq.1,fun z hz => hq.2 z (forward π hz)⟩
  exact ⟨⟨forward π hp.1.1,fun q hq => hp.1.2 q (h.feasible hp.1.1 hq)⟩,
    fun q r hq hr => hp.2 q r (orig q hq) (orig r hr)⟩

theorem chooseRows [Fintype δ] (𝓑 : Finset (Finset α)) (w : α → δ → ℤ) :
    ∃ (κ : Type v) (_ : Fintype κ) (π : κ → δ), Function.Injective π ∧
      Covers 𝓑 w π ∧ Fintype.card κ = effectiveRank 𝓑 w := by
  obtain ⟨κ,π,inj,span,ind⟩ := exists_linearIndependent' ℝ (rows 𝓑 w)
  let _ := Fintype.ofInjective π inj
  refine ⟨κ,inferInstance,π,inj,span,?_⟩
  unfold effectiveRank
  rw [← span,finrank_span_eq_card ind]

theorem effectiveRank_le [Fintype δ] (𝓑 : Finset (Finset α)) (w : α → δ → ℤ) :
    effectiveRank 𝓑 w ≤ Fintype.card δ := by
  obtain ⟨κ,inst,π,inj,_,eq⟩ := chooseRows 𝓑 w
  rw [← eq]
  exact Fintype.card_le_of_injective π inj

end EF.LP
end
