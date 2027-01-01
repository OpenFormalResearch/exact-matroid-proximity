module
public import EF.SharpCenter

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {w : α → δ → ℤ} {A : Finset α} {s : δ → ℤ}

/-- Even when a prescribed integral optimum is tied, a continuous optimum
lies in its closed ball for the effective-rank radius. -/
theorem dictionarySide (val : Valued 𝓑 c) (ha : A ∈ 𝓑)
    (D : ℕ) (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    (eq : ∀ a, (∑ e ∈ A, w e a) = s a)
    (best : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c A ≤ c C) :
    ∃ q, Optimal (col 𝓑 w) (obj 𝓑 c) (fun a => (s a : ℝ)) q ∧
      (∑ e, |marginal q e - inc A e|) ≤ (dictionaryRadius 𝓑 w D 0 : ℝ) := by
  let b : δ → ℝ := fun a => (s a : ℝ)
  let R : ℝ := dictionaryRadius 𝓑 w D 0
  let T := {q | Feas (col 𝓑 w) b q} ∩ {q | (∑ e, |marginal q e - inc A e|) ≤ R}
  have cp : IsCompact T := (Existence.compact_feas _ _).inter_right (Side.closed_ball A R)
  have approx (ε : ℝ) (pos : 0 < ε) : ∃ p ∈ T, ∀ q, Feas (col 𝓑 w) b q →
      avg p (obj 𝓑 c) ≤ avg q (obj 𝓑 c) + ε := by
    obtain ⟨c',v,close,strict⟩ := Side.perturb val ha pos
    obtain ⟨q,hq⟩ := atom_feasible ha eq
    obtain ⟨p,hp⟩ := exists_vertex hq c'
    obtain ⟨B,hb,hit,low,dist⟩ :=
      dictionaryProximity v hp D 0 diam s ⟨A,ha,eq⟩ (fun _ => by simp)
    have same := strict B hb (best B hb hit) (low A ha eq)
    subst B
    refine ⟨p,⟨hp.1.1,dist⟩,fun y hy => ?_⟩
    have control (C : ↥𝓑) : obj 𝓑 c C ≤ obj 𝓑 c' C ∧ obj 𝓑 c' C ≤ obj 𝓑 c C + ε :=
      close C.val
    exact (Side.compare control hp.1.1.1).1.trans
      ((hp.1.2 y hy).trans (Side.compare control hy.1).2)
  obtain ⟨x,hx,_⟩ := approx 1 zero_lt_one
  obtain ⟨q,hq,minimum⟩ := cp.exists_isMinOn ⟨x,hx⟩
    (avg_continuous (obj 𝓑 c)).continuousOn
  refine ⟨q,⟨hq.1,?_⟩,hq.2⟩
  intro y hy
  by_contra bad
  have gap : 0 < avg q (obj 𝓑 c) - avg y (obj 𝓑 c) := sub_pos.mpr (lt_of_not_ge bad)
  obtain ⟨p,hp,ap⟩ := approx _ (half_pos gap)
  have lo : avg q (obj 𝓑 c) ≤ avg p (obj 𝓑 c) := minimum hp
  linarith only [lo,gap,ap y hy]

end EF.LP
end
