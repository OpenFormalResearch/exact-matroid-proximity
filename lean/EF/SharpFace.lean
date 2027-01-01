module
public import EF.Extended

@[expose] public section
noncomputable section
namespace EF.LP.Face
open Finset EF.Measure
universe u v
variable {α : Type u} [DecidableEq α] {δ : Type v}
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p q r z : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ} {S : Finset α}

def Fixed (p : ↥𝓑 → ℝ) (S : Finset α) (q : ↥𝓑 → ℝ) : Prop :=
  ∀ e ∉ S, marginal q e = marginal p e

theorem Fixed.closed (p : ↥𝓑 → ℝ) (S : Finset α) :
    IsClosed {q | Fixed p S q} := by
  unfold Fixed
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro e
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (avg_continuous _) continuous_const

theorem compact (h : Optimal (col 𝓑 w) (obj 𝓑 c) b p) (S : Finset α) :
    IsCompact {q | Optimal (col 𝓑 w) (obj 𝓑 c) b q ∧ Fixed p S q} := by
  have eq : {q | Optimal (col 𝓑 w) (obj 𝓑 c) b q ∧ Fixed p S q} =
      ({q | Feas (col 𝓑 w) b q} ∩
       {q | avg q (obj 𝓑 c) = avg p (obj 𝓑 c)}) ∩ {q | Fixed p S q} := by
    ext q
    constructor
    · rintro ⟨hq,f⟩
      exact ⟨⟨hq.1,le_antisymm (hq.2 p h.1) (h.2 q hq.1)⟩,f⟩
    rintro ⟨⟨hq,e⟩,f⟩
    exact ⟨⟨hq,fun r hr => Eq.trans_le e (h.2 r hr)⟩,f⟩
  rw [eq]
  exact ((Existence.compact_feas _ _).inter_right
    (isClosed_eq (avg_continuous _) continuous_const)).inter_right (Fixed.closed p S)

theorem Fixed.split (hp : Prob p) (hq : Prob q) (hr : Prob r)
    (cover : ∀ e, varies p e → e ∈ S) (hz : Fixed p S z)
    (mid : ∀ e, marginal q e + marginal r e = 2 * marginal z e) : Fixed p S q := by
  obtain ⟨A,pos⟩ := hp.witness
  intro e out
  have eq := Distance.constant hp pos (fun h => out (cover e h))
  obtain ⟨ql,qu⟩ := Distance.box hq e
  obtain ⟨rl,ru⟩ := Distance.box hr e
  have m := mid e
  rw [hz e out,eq] at m
  rw [eq]
  unfold inc at *
  split at m <;> split <;> first | contradiction | linarith only [ql,qu,rl,ru,m]

variable [Fintype α]

/-- Optimize a continuous affine statistic over the face with fixed outside
coordinates. An energy tie break produces a vertex of the full optimum set. -/
theorem vertex (hp : Optimal (col 𝓑 w) (obj 𝓑 c) b p) (cover : ∀ e, varies p e → e ∈ S)
    (g : (↥𝓑 → ℝ) → ℝ) (cont : Continuous g)
    (affine : ∀ (q r z : ↥𝓑 → ℝ), Prob q → Prob r → Prob z →
      (∀ e, marginal q e + marginal r e = 2 * marginal z e) → g q + g r = 2 * g z) :
    ∃ q, Vertex c w b q ∧ Fixed p S q ∧ g p ≤ g q := by
  let T := {q | Optimal (col 𝓑 w) (obj 𝓑 c) b q ∧ Fixed p S q}
  have cp : IsCompact T := compact hp S
  have me : p ∈ T := ⟨hp,fun _ _ => rfl⟩
  obtain ⟨x,hx,maxg⟩ := cp.exists_isMaxOn ⟨p,me⟩ cont.continuousOn
  have cp' := cp.inter_right (isClosed_eq cont (continuous_const (y := g x)))
  obtain ⟨z,⟨hz,ez⟩,maxe⟩ := cp'.exists_isMaxOn ⟨x,hx,rfl⟩
    Existence.continuous_energy.continuousOn
  have eq : g z = g x := ez
  refine ⟨z,⟨hz.1,?_⟩,hz.2,(show g p ≤ g x from maxg me).trans_eq eq.symm⟩
  intro q r hq hr mid
  have fq := Fixed.split hp.1.1 hq.1.1 hr.1.1 cover hz.2 mid
  have fr := Fixed.split hp.1.1 hr.1.1 hq.1.1 cover hz.2
    (fun e => (add_comm _ _).trans (mid e))
  have tq : q ∈ T := ⟨hq,fq⟩
  have tr : r ∈ T := ⟨hr,fr⟩
  have a := affine q r z hq.1.1 hr.1.1 hz.1.1.1 mid
  have lo : g q ≤ g x := maxg tq
  have hi : g r ≤ g x := maxg tr
  have l : g q = g x := by linarith only [a,lo,hi,eq]
  have u : g r = g x := by linarith only [a,lo,hi,eq]
  exact Existence.extreme (maxe ⟨tq,l⟩) (maxe ⟨tr,u⟩) mid

end EF.LP.Face
end
