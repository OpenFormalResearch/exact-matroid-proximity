module
public import EF.LPSmallFace
public import EF.LPSide
public import EF.LPCenter

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}


variable {A B : Finset α} {s : δ → ℤ}

/-- Expose two and only two exact integer minima. This includes every
edge of the ordinary exact-basis hull by choosing a linear objective. -/
theorem exposed_pair (v : Valued 𝓑 c) (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (pos : 1 ≤ Fintype.card δ)
    (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (ea : ∀ a, (∑ e ∈ A, w e a) = s a)
    (eb : ∀ a, (∑ e ∈ B, w e a) = s a)
    (ba : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c A ≤ c C)
    (bb : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c B ≤ c C)
    (only : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) →
      (∀ D ∈ 𝓑, (∀ a, (∑ e ∈ D, w e a) = s a) → c C ≤ c D) →
      C = A ∨ C = B) :
    (∑ e, |inc A e - inc B e|) ≤ 2 * (radius (Fintype.card δ) Δ 0 : ℝ) := by
  by_contra! gt
  let L := ∑ e, |inc A e - inc B e|
  have tri (x : α → ℝ) :
      L ≤ (∑ e, |x e - inc A e|) + (∑ e, |x e - inc B e|) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [abs_sub_comm (x e) (inc A e)]
    exact abs_sub_le _ _ _
  obtain ⟨q,hq,lo⟩ := close_side v ha Δ bd ea ba
  obtain ⟨r,hr,hi⟩ := close_side v hb Δ bd eb bb
  change 2 * (radius (Fintype.card δ) Δ 0 : ℝ) < L at gt
  obtain ⟨p,hp,hmid,S,sz,cover⟩ := center v A (L/2) hq hr (by linarith)
    (by linarith [tri (marginal r)])
  obtain ⟨C,hc,ec,bc,near⟩ := sparse_proximity v hp pos S sz cover Δ bd s
    ⟨A,ha,ea⟩ (fun _ => rfl)
  rcases only C hc ec bc with h|h
  · rw [h] at near
    linarith
  · rw [h] at near
    linarith [tri (marginal p)]

end EF.LP

