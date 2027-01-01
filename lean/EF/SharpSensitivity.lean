module
public import EF.Sensitivity
public import EF.SharpEffective

@[expose] public section
noncomputable section
open scoped Classical
namespace EF.LP
open Finset
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

/-- A radius depending on the attainable rank and actual distinct labels. -/
def dictionaryRadius (𝓑 : Finset (Finset α)) (w : α → δ → ℤ) (D d : ℕ) :=
  effectiveRadius (effectiveRank 𝓑 w) (univ.image w).card D d

theorem dictionaryProximity (val : Valued 𝓑 c) (h : Vertex c w b p)
    (D d : ℕ) (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ)) (s : δ → ℤ)
    (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, w e a) = s a)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c B ≤ c C) ∧
      (∑ e, |marginal p e - inc B e|) ≤ (dictionaryRadius 𝓑 w D d : ℝ) := by
  let U := univ.image w
  let g (e : α) : ↥U := ⟨w e,mem_image_of_mem _ (mem_univ _)⟩
  have bd (i j : ↥U) (a : δ) : |i.val a - j.val a| ≤ (D : ℤ) := by
    obtain ⟨e,_,he⟩ := mem_image.mp i.property
    obtain ⟨f,_,hf⟩ := mem_image.mp j.property
    rw [← he,← hf]
    exact diam e f a
  have h' := effectiveProximity val h Subtype.val g (fun _ => rfl) D d bd s reach gap
  rw [Fintype.card_coe] at h'
  exact h'

/-- The same improved radius applies at both ends of integral sensitivity. -/
theorem dictionarySensitivity (val : Valued 𝓑 c)
    (D d : ℕ) (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    {A : Finset α} (ha : A ∈ 𝓑) (s t : δ → ℤ)
    (eq : ∀ a, (∑ e ∈ A, w e a) = s a)
    (best : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c A ≤ c C)
    (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, w e a) = t a)
    (gap : ∀ a, |s a - t a| ≤ (d : ℤ) * D) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, w e a) = t a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = t a) → c B ≤ c C) ∧
      (∑ e, |inc A e - inc B e|) ≤
        (dictionaryRadius 𝓑 w D 0 : ℝ) + (dictionaryRadius 𝓑 w D d : ℝ) := by
  obtain ⟨c',v,ordered,strict⟩ := break_tie val ha
  obtain ⟨q,hq⟩ := atom_feasible ha eq
  obtain ⟨p,hp⟩ := exists_vertex hq c'
  obtain ⟨A',ha',eq',best',d₀⟩ :=
    dictionaryProximity v hp D 0 diam s ⟨_,ha,eq⟩ (fun _ => by simp)
  have same : A' = A := strict _ ha' (best _ ha' eq') (best' _ ha eq)
  subst A'
  obtain ⟨B,hb,hit,low,d₁⟩ :=
    dictionaryProximity v hp D d diam t reach (fun a => by exact_mod_cast gap a)
  refine ⟨B,hb,hit,fun C hc e => ordered B hb C hc (low C hc e),?_⟩
  refine le_trans ?_ (add_le_add d₀ d₁)
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [abs_sub_comm (marginal p e) (inc A e)]
  exact abs_sub_le _ _ _

end EF.LP
end
