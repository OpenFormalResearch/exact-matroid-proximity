module
public import EF.SharpRank

@[expose] public section
noncomputable section
namespace EF.LP
open Finset
universe u v w
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {ι : Type w} [Fintype ι] {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

/-- In rank zero every feasible target is forced. -/
def effectiveRadius (r T D d : ℕ) : ℕ :=
  if r = 0 then 0 else sharpRadius r T D d

theorem zero_adjusted (val : Valued 𝓑 c) (h : Vertex c w b p)
    (u : ι → δ → ℤ) (g : α → ι) (hw : ∀ e, w e = u (g e))
    (D d : ℕ) (bd : ∀ i j a, |u i a - u j a| ≤ (D : ℤ)) (s : δ → ℤ)
    (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, w e a) = s a)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c B ≤ c C) ∧
      (∑ e, |marginal p e - inc B e|) ≤
        (effectiveRadius (Fintype.card δ) (Fintype.card ι) D d : ℝ) := by
  by_cases empty : Fintype.card δ = 0
  · have no := Fintype.card_eq_zero_iff.mp empty
    have hw' (e : α) : w e = (fun _ => 0) := by
      funext a
      exact isEmptyElim a
    have bound := sharpProximity val h (fun _ : Unit => fun _ => 0)
      (fun _ => ()) hw' D d (fun _ _ a => isEmptyElim a) s reach gap
    have z : sharpRadius 0 1 D d = 0 := by
      simp [sharpRadius]
    simpa only [effectiveRadius,empty,ite_true,Fintype.card_unit,z] using bound
  rw [effectiveRadius,ite_eq_right empty]
  exact sharpProximity val h u g hw D d bd s reach gap

/-- Only a spanning set of rows of the attainable weight difference matrix
is needed. Neither independent raw rows nor a full-dimensional image is assumed. -/
theorem effectiveProximity (val : Valued 𝓑 c) (h : Vertex c w b p)
    (u : ι → δ → ℤ) (g : α → ι) (hw : ∀ e, w e = u (g e))
    (D d : ℕ) (bd : ∀ i j a, |u i a - u j a| ≤ (D : ℤ)) (s : δ → ℤ)
    (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, w e a) = s a)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c B ≤ c C) ∧
      (∑ e, |marginal p e - inc B e|) ≤
        (effectiveRadius (effectiveRank 𝓑 w) (Fintype.card ι) D d : ℝ) := by
  obtain ⟨κ,inst,π,_,span,rank⟩ := chooseRows 𝓑 w
  obtain ⟨T,m,eq⟩ := reach
  have hit (A : Finset α) (e : ∀ i, (∑ x ∈ A, w x i) = s i) :
      ∀ j, (∑ x ∈ A, restrictRows w π x j) = (s ∘ π) j := fun j => e (π j)
  have label (e) : restrictRows w π e = restrictRows u π (g e) := by
    funext j
    exact congrFun (hw e) (π j)
  obtain ⟨B,hb,met,low,dist⟩ := zero_adjusted val (span.vertex h) (restrictRows u π)
    g label D d (fun i j a => bd i j (π a)) (s ∘ π) ⟨T,m,hit T eq⟩ (fun a => gap (π a))
  have same := span.equalWeight hb m (fun j => (met j).trans (hit T eq j).symm)
  rw [rank] at dist
  exact ⟨B,hb,fun i => (same i).trans (eq i),fun C hc e => low C hc (hit C e),dist⟩

end EF.LP
end
