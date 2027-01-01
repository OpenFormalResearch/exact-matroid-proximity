module
public import EF.SharpEdge

@[expose] public section
noncomputable section
namespace EF.LP
open Finset
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]

/-- Real linear objectives on actual Mathlib matroids. The prescribed
continuous vertex and the integral optimum may have different targets. -/
theorem dictionaryOptimization (M : Matroid α) (w : α → δ → ℤ) (c : α → ℝ)
    (b : δ → ℝ) (s : δ → ℤ) (D d : ℕ)
    (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    (reach : ∃ C : Finset α, M.IsBase ↑C ∧ ∀ a, (∑ e ∈ C, w e a) = s a)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D)
    (x : α → ℝ) (hx : Slice M w b x)
    (opt : ∀ y, Slice M w b y → (∑ e, x e * c e) ≤ ∑ e, y e * c e)
    (ext : ∀ y z, Slice M w b y → Slice M w b z →
      (∀ e, y e + z e = 2 * x e) → ∀ e, y e = x e) :
    ∃ B : Finset α, M.IsBase ↑B ∧ (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C : Finset α, M.IsBase ↑C → (∀ a, (∑ e ∈ C, w e a) = s a) →
        (∑ e ∈ B, c e) ≤ ∑ e ∈ C, c e) ∧
      (∑ e, |x e - inc B e|) ≤ (dictionaryRadius (bases M) w D d : ℝ) := by
  obtain ⟨p,eq,h⟩ := hx.lift c opt ext
  obtain ⟨R,hr,hit⟩ := reach
  obtain ⟨B,hb,good,best,dist⟩ := dictionaryProximity (modular_valued M c) h D d diam s
    ⟨R,mem_bases.mpr hr,hit⟩ gap
  rw [eq] at dist
  exact ⟨B,mem_bases.mp hb,good,fun C hc => best C (mem_bases.mpr hc),dist⟩

/-- The same effective parameters for an arbitrary pair of exact bases
exposed by one real linear functional. -/
theorem linearDictionaryEdge (M : Matroid α) (w : α → δ → ℤ) (c : α → ℝ)
    (s : δ → ℤ) (D : ℕ) (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    {A B : Finset α} (ha : M.IsBase ↑A) (hb : M.IsBase ↑B)
    (ea : ∀ a, (∑ e ∈ A, w e a) = s a)
    (eb : ∀ a, (∑ e ∈ B, w e a) = s a)
    (ba : ∀ C : Finset α, M.IsBase ↑C → (∀ a, (∑ e ∈ C, w e a) = s a) →
      (∑ e ∈ A, c e) ≤ ∑ e ∈ C, c e)
    (bb : ∀ C : Finset α, M.IsBase ↑C → (∀ a, (∑ e ∈ C, w e a) = s a) →
      (∑ e ∈ B, c e) ≤ ∑ e ∈ C, c e)
    (only : ∀ C : Finset α, M.IsBase ↑C → (∀ a, (∑ e ∈ C, w e a) = s a) →
      (∀ E : Finset α, M.IsBase ↑E → (∀ a, (∑ e ∈ E, w e a) = s a) →
        (∑ e ∈ C, c e) ≤ ∑ e ∈ E, c e) → C = A ∨ C = B) :
    (∑ e, |inc A e - inc B e|) ≤
      2 * (dictionaryRadius (bases M) w D 0 : ℝ) +
        2 * ((effectiveRank (bases M) w : ℝ) + 1) :=
  dictionaryEdge (modular_valued M c) (mem_bases.mpr ha) (mem_bases.mpr hb)
    D diam ea eb (fun C hc => ba C (mem_bases.mp hc)) (fun C hc => bb C (mem_bases.mp hc))
    (fun C hc e low => only C (mem_bases.mp hc) e (fun E he => low E (mem_bases.mpr he)))

end EF.LP
end
