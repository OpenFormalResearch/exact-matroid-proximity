module
public import EF.SharpFaceDistance

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v z
variable {α : Type u} [DecidableEq α] {δ : Type v} {κ : Type z}
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p q r : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}
variable {π : κ → δ}

omit [DecidableEq α] in
theorem Covers.forward_opt (span : Covers 𝓑 w π)
    (p : ↥𝓑 → ℝ) (hp : Optimal (col 𝓑 w) (obj 𝓑 c) b p) :
    Optimal (col 𝓑 (restrictRows w π)) (obj 𝓑 c) (b ∘ π) p :=
  ⟨forward π hp.1,fun q hq => hp.2 q (span.feasible hp.1 hq)⟩

omit [DecidableEq α] in
theorem Covers.recover_opt (span : Covers 𝓑 w π)
    (hp : Feas (col 𝓑 w) b p)
    (hq : Optimal (col 𝓑 (restrictRows w π)) (obj 𝓑 c) (b ∘ π) q) :
    Optimal (col 𝓑 w) (obj 𝓑 c) b q :=
  ⟨span.feasible hp hq.1,fun r hr => hq.2 r (forward π hr)⟩

variable [Fintype α] [Fintype δ]

/-- One added distance equation suffices. Selecting opposite extreme points
inside the fixed-coordinate face avoids any connectivity theorem. -/
theorem effectiveCenter (val : Valued 𝓑 c) (A : Finset α) (P : ℝ)
    (hq : Optimal (col 𝓑 w) (obj 𝓑 c) b q)
    (hr : Optimal (col 𝓑 w) (obj 𝓑 c) b r)
    (lo : (∑ e, |marginal q e - inc A e|) ≤ P)
    (hi : P ≤ ∑ e, |marginal r e - inc A e|) :
    ∃ x y : ↥𝓑 → ℝ, Vertex c w b x ∧ Vertex c w b y ∧
      (∑ e, |marginal x e - inc A e|) ≤ P ∧ P ≤ (∑ e, |marginal y e - inc A e|) ∧
      (∑ e, |marginal x e - marginal y e|) ≤ 2 * ((effectiveRank 𝓑 w : ℝ) + 1) := by
  obtain ⟨κ,inst,π,_,span,rank⟩ := chooseRows 𝓑 w
  obtain ⟨z,hz,dist,S,size,cover⟩ := center val A P
    (span.forward_opt q hq) (span.forward_opt r hr) lo hi
  obtain ⟨x,y,hx,hy,l,u,short⟩ := Face.straddle (span.recover_opt hq.1 hz) cover A
  refine ⟨x,y,hx,hy,l.trans_eq dist,dist.symm.trans_le u,short.trans ?_⟩
  rw [rank] at size
  exact_mod_cast size

end EF.LP
end
