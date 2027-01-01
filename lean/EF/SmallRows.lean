module
public import EF.SmallLight

/-! Expand a matrix of multiplicities to distinct copies, together with
d additional padding labels. Collapsing the selected copies works for
cardinality, vector coordinates and real charges by one sum identity. -/
@[expose] public section
namespace EF.Small
open Finset
open scoped Classical
universe u v w
variable {ι : Type u} {κ : Type v} {γ : Type w} {d : ℕ}

abbrev Copy (f : ι → κ → ℕ) (d : ℕ) := (Σ i, Σ j, Fin (f i j)) ⊕ Fin d

def spread (f : ι → κ → ℕ) (v : ι → κ → γ) (p : Fin d → γ) : Copy f d → γ :=
  Sum.elim (fun x ↦ v x.1 x.2.1) p

noncomputable def counts (f : ι → κ → ℕ) (B : Finset (Copy f d)) (i : ι) (j : κ) : ℕ :=
  (univ.filter (fun r : Fin (f i j) ↦ Sum.inl ⟨i, j, r⟩ ∈ B)).card

theorem counts_le (f : ι → κ → ℕ) (B : Finset (Copy f d)) (i : ι) (j : κ) :
    counts f B i j ≤ f i j := by
  unfold counts
  exact (card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _))

variable [Fintype ι] [Fintype κ]

theorem num_copies (f : ι → κ → ℕ) (d : ℕ) :
    Fintype.card (Copy f d) = (∑ i, ∑ j, f i j) + d := by
  simp only [Copy, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]

theorem sum_all [AddCommMonoid γ] (f : ι → κ → ℕ) (v : ι → κ → γ) (p : Fin d → γ) :
    (∑ x, spread f v p x) = (∑ i, ∑ j, f i j • v i j) + ∑ a, p a := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, spread, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
    Fintype.card_fin]

theorem sum_selected [AddCommMonoid γ] (f : ι → κ → ℕ) (B : Finset (Copy f d))
    (pure : ∀ a : Fin d, Sum.inr a ∉ B) (g : Copy f d → γ) (v : ι → κ → γ)
    (orig : ∀ i j r, g (.inl ⟨i, j, r⟩) = v i j) :
    (∑ x ∈ B, g x) = ∑ i, ∑ j, counts f B i j • v i j := by
  let selected (x : Copy f d) := if x ∈ B then g x else 0
  have pad : ∑ a : Fin d, selected (.inr a) = 0 :=
    Fintype.sum_eq_zero _ (fun a ↦ ite_eq_right (pure a))
  calc
    _ = ∑ x, selected x := by
      unfold selected
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = _ := by
      rw [Fintype.sum_sum_type, pad, add_zero, Fintype.sum_sigma]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ ↦ ?_
      unfold selected
      simp_rw [orig]
      rw [← sum_filter, sum_const]
      rfl

theorem counts_sum (f : ι → κ → ℕ) (B : Finset (Copy f d))
    (pure : ∀ a : Fin d, Sum.inr a ∉ B) :
    (∑ i, ∑ j, counts f B i j) = B.card := by
  simpa using (sum_selected f B pure (fun _ ↦ (1 : ℕ))
    (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)).symm

end EF.Small
end
