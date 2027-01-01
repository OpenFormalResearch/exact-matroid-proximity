module
public import EF.SharpSide

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {w : α → δ → ℤ} {A B : Finset α} {s : δ → ℤ}

/-- A pair singled out by the valuation has bounded length in the
effective parameters. Also applies to zero-dimensional weight images. -/
theorem dictionaryEdge (val : Valued 𝓑 c) (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (D : ℕ) (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    (ea : ∀ a, (∑ e ∈ A, w e a) = s a)
    (eb : ∀ a, (∑ e ∈ B, w e a) = s a)
    (ba : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c A ≤ c C)
    (bb : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c B ≤ c C)
    (only : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) →
      (∀ E ∈ 𝓑, (∀ a, (∑ e ∈ E, w e a) = s a) → c C ≤ c E) →
      C = A ∨ C = B) :
    (∑ e, |inc A e - inc B e|) ≤
      2 * (dictionaryRadius 𝓑 w D 0 : ℝ) + 2 * ((effectiveRank 𝓑 w : ℝ) + 1) := by
  by_contra! gt
  let L := ∑ e, |inc A e - inc B e|
  let R : ℝ := dictionaryRadius 𝓑 w D 0
  change 2*R + 2*((effectiveRank 𝓑 w : ℝ)+1) < L at gt
  have big : 2*R < L := by
    linarith only [gt,show (0 : ℝ) ≤ (effectiveRank 𝓑 w : ℝ) from Nat.cast_nonneg _]
  have tri (x : α → ℝ) :
      L ≤ (∑ e, |x e - inc A e|) + (∑ e, |x e - inc B e|) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [abs_sub_comm (x e) (inc A e)]
    exact abs_sub_le _ _ _
  obtain ⟨q,hq,lo⟩ := dictionarySide val ha D diam ea ba
  obtain ⟨r,hr,hi⟩ := dictionarySide val hb D diam eb bb
  obtain ⟨x,y,vx,vy,dx,dy,short⟩ := effectiveCenter val A (L/2) hq hr
    (by linarith only [lo,big]) (by linarith only [hi,big,tri (marginal r)])
  have xA : (∑ e, |marginal x e - inc A e|) ≤ R := by
    obtain ⟨C,hc,ec,bc,near⟩ :=
      dictionaryProximity val vx D 0 diam s ⟨A,ha,ea⟩ (fun _ => by simp)
    rcases only C hc ec bc with h|h
    · rwa [h] at near
    rw [h] at near
    linarith only [near,dx,big,tri (marginal x)]
  have yB : (∑ e, |marginal y e - inc B e|) ≤ R := by
    obtain ⟨C,hc,ec,bc,near⟩ :=
      dictionaryProximity val vy D 0 diam s ⟨A,ha,ea⟩ (fun _ => by simp)
    rcases only C hc ec bc with h|h
    · rw [h] at near
      linarith only [near,dy,big]
    rwa [h] at near
  have chain : L ≤ (∑ e, |marginal x e - inc A e|) +
      (∑ e, |marginal x e - marginal y e|) + ∑ e, |marginal y e - inc B e| := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [abs_sub_comm (marginal x e) (inc A e)]
    linarith only [abs_sub_le (inc A e) (marginal x e) (inc B e),
      abs_sub_le (marginal x e) (marginal y e) (inc B e)]
  linarith only [gt,chain,short,xA,yB]

end EF.LP
end
