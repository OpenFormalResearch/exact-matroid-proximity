module
public import EF.GridSample

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
universe u z
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {δ : Type z}
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ}
variable {b : δ → ℝ} {x : ι → ℝ} {a : ℝ}
variable {α : Type u} [Fintype α] [DecidableEq α] {l : ι → ℤ} {g : α → ι}

/-- Maximizing slot energy over all lifts of a prescribed optimal mean
gives a vertex in the full space of optimal slot marginals. -/
theorem select_vertex {p : ↥(family X l g) → ℝ}
    (h : Feas (col (family X l g) (w ∘ g)) (shifted l w b) p)
    (ep : mean l g p = x) (cost : avg p (obj (family X l g) (fun A => c (point l g A))) = a)
    (low : ∀ y d, Law X c w b y d → a ≤ d)
    (ext : ∀ y z, Law X c w b y a → Law X c w b z a →
      (∀ i, y i + z i = 2 * x i) → ∀ i, y i = x i) :
    ∃ q : ↥(family X l g) → ℝ,
      LP.Vertex (fun A => c (point l g A)) (w ∘ g) (shifted l w b) q ∧ mean l g q = x := by
  let F := family X l g
  let v := col F (w ∘ g)
  let d := shifted l w b
  let fee := obj F (fun A => c (point l g A))
  let T := {q | Feas v d q ∧ avg q fee = a ∧ mean l g q = x}
  have cp : IsCompact T := by
    have closed : IsClosed {q : ↥F → ℝ | mean l g q = x} := by
      refine isClosed_eq ?_ continuous_const
      exact continuous_pi fun _ => avg_continuous _
    exact (Existence.compact_feas v d).inter_right
      ((isClosed_eq (avg_continuous fee) (continuous_const (y := a))).inter closed)
  obtain ⟨q,⟨hq,eq,mq⟩,maxq⟩ := cp.exists_isMaxOn ⟨p,h,cost,ep⟩
    Existence.continuous_energy.continuousOn
  have opt : Optimal v fee d q :=
    ⟨hq,fun r hr => eq.trans_le (low _ _ (Law.of_slots hr c))⟩
  have back (r) (o : Optimal v fee d r) : avg r fee = a ∧ Law X c w b (mean l g r) a := by
    have z : avg r fee = a := (le_antisymm (o.2 q hq) (opt.2 r o.1)).trans eq
    exact ⟨z,z ▸ Law.of_slots o.1 c⟩
  refine ⟨q,⟨opt,?_⟩,mq⟩
  intro r t hr ht mid
  have balance (i) : mean l g r i + mean l g t i = 2 * x i :=
    (mean_mid hq.1 hr.1.1 ht.1.1 mid l g i).trans (congrArg (fun f => 2*f i) mq)
  obtain ⟨r1,r2⟩ := back r hr
  obtain ⟨t1,t2⟩ := back t ht
  have mr : mean l g r = x := funext (ext _ _ r2 t2 balance)
  have mt : mean l g t = x := funext (ext _ _ t2 r2 (fun i => (add_comm _ _).trans (balance i)))
  exact Existence.extreme (maxq ⟨hr.1,r1,mr⟩) (maxq ⟨ht.1,t1,mt⟩) mid

/-- For every competitor, one finite box contains both a lift of it
and an optimal slot vertex projecting exactly to the given mean. -/
theorem Vertex.lift (h : Vertex X c w b x) {y : ι → ℤ} (hy : y ∈ X) :
    ∃ l U, (∃ A ∈ family X l (tag U), point l (tag U) A = y) ∧
      ∃ p : ↥(family X l (tag U)) → ℝ,
        LP.Vertex (fun A => c (point l (tag U) A)) (w ∘ tag U) (shifted l w b) p ∧
        mean l (tag U) p = x := by
  obtain ⟨a,law,low,ext⟩ := h
  obtain ⟨l,U,extra,p,hp,e,d⟩ := law.lift hy
  exact ⟨l,U,extra,select_vertex hp e d low ext⟩

end EF.Grid
end
