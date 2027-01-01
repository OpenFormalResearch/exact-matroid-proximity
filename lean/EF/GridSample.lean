module
public import EF.GridLP

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
open scoped Classical
universe u z
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {δ : Type z}
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ}
variable {b : δ → ℝ} {x : ι → ℝ} {a : ℝ}

theorem Law.of_slots {α : Type u} [Fintype α] [DecidableEq α]
    {l : ι → ℤ} {g : α → ι} {p : ↥(family X l g) → ℝ}
    (h : Feas (col (family X l g) (w ∘ g)) (shifted l w b) p)
    (c : (ι → ℤ) → ℝ) :
    Law X c w b (mean l g p) (avg p (obj (family X l g) (fun A => c (point l g A)))) :=
  ⟨↥(family X l g),inferInstance,fun A => point l g A.val,p,
    fun A => mem_family.mp A.property,h.1,(feasible_iff h.1).mp h,fun _ => rfl,rfl⟩

/-- There is one box containing any given finite support and one extra
competitor. Feasibility inside the box still tests the original domain. -/
theorem sample_box {σ : Type u} [Fintype σ] (z : σ → ι → ℤ) (support : ∀ j, z j ∈ X)
    {y : ι → ℤ} (hy : y ∈ X) :
    ∃ l U, (∃ A ∈ family X l (tag U), point l (tag U) A = y) ∧
      ∀ j, ∃ A : ↥(family X l (tag U)), point l (tag U) A.val = z j := by
  let S := insert y (univ.image z)
  have ne : S.Nonempty := ⟨y,mem_insert_self _ _⟩
  have bounds (i : ι) : ∃ l : ℤ, ∃ U : ℕ, ∀ x ∈ S, l ≤ x i ∧ x i ≤ l + U := by
    obtain ⟨a,_,low⟩ := exists_min_image S (fun x => x i) ne
    obtain ⟨b,_,high⟩ := exists_max_image S (fun x => x i) ne
    refine ⟨a i,(b i-a i).toNat,?_⟩
    intro x hx
    have hi := high x hx
    exact ⟨low x hx,by omega⟩
  choose l U fit using bounds
  have lift (x) (hx : x ∈ X) (xs : x ∈ S) :
      ∃ A ∈ family X l (tag U), point l (tag U) A = x := by
    obtain ⟨A,eq⟩ := encode (l := l) (U := U) (x := x)
      (fun i => (fit i x xs).1) (fun i => (fit i x xs).2)
    exact ⟨A,mem_family.mpr (eq.symm ▸ hx),eq⟩
  refine ⟨l,U,lift y hy (mem_insert_self _ _),?_⟩
  intro j
  obtain ⟨A,ha,eq⟩ := lift (z j) (support j)
    (mem_insert_of_mem (mem_image_of_mem z (mem_univ j)))
  exact ⟨⟨A,ha⟩,eq⟩

/-- Pool equal slot representatives, preserving cost, projected mean and
weight equations exactly. -/
theorem Law.lift (h : Law X c w b x a) {y : ι → ℤ} (hy : y ∈ X) :
    ∃ l U, (∃ A ∈ family X l (tag U), point l (tag U) A = y) ∧
      ∃ p : ↥(family X l (tag U)) → ℝ,
        Feas (col (family X l (tag U)) (w ∘ tag U)) (shifted l w b) p ∧
        mean l (tag U) p = x ∧
        avg p (obj (family X l (tag U)) (fun A => c (point l (tag U) A))) = a := by
  obtain ⟨σ,inst,z,p,mem,hp,hw,hx,ha⟩ := h
  obtain ⟨l,U,extra,all⟩ := sample_box z mem hy
  choose f hf using all
  have prob : Prob (pool f p) := ⟨pool_nonneg f hp.1,(pool_total f p).trans hp.2⟩
  refine ⟨l,U,extra,pool f p,(feasible_iff prob).mpr ?_,?_,?_⟩
  · intro k
    rw [pooled]
    simp only [hf]
    exact hw k
  · funext i
    rw [mean,pooled]
    simp only [hf]
    exact hx i
  rw [pooled]
  simp only [obj,hf]
  exact ha

end EF.Grid
end
