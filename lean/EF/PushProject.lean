module
public import EF.PushLabel

/-! Project onto an arbitrary labelling using only the finite union of
the family. The only operation required on count vectors is to absorb
one label of multiplicity at most one into a second label. -/
@[expose] public section
namespace EF.Push
open Finset
universe u v w
variable {α : Type u} [DecidableEq α] {ι : Type w} [DecidableEq ι]
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
  {C D : Finset α}

def Merge (𝓑 : Finset (Finset α)) (cost : Finset α → Γ) (ι : Type w) [DecidableEq ι] : Prop :=
  ∀ {d : Finset α → ι → ℕ}, Projected 𝓑 cost d → ∀ {a b : ι}, a ≠ b →
    (∀ C ∈ 𝓑, d C a ≤ 1) → Projected 𝓑 cost (fuse d a b)

theorem merged (merge : Merge 𝓑 cost (α ⊕ ι)) (val : Valued 𝓑 cost)
    (g : α → ι) (S : Finset α) : Projected 𝓑 cost (counts (tag g S)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [tag_empty]
    exact start val
  | @insert x S fresh ih =>
    rw [tag_insert g fresh]
    exact merge ih (by simp) (fun C _ ↦ small g S x C)

def support (𝓑 : Finset (Finset α)) := 𝓑.biUnion id

omit [DecidableEq ι] in
theorem full (hc : C ∈ 𝓑) (g : α → ι) (e : α) (he : e ∈ C) :
    tag g (support 𝓑) e = .inr (g e) := by
  have mem : e ∈ support 𝓑 := mem_biUnion.mpr ⟨C,hc,he⟩
  exact ite_eq_left mem

theorem right (hc : C ∈ 𝓑) (g : α → ι) (j : ι) :
    counts (tag g (support 𝓑)) C (.inr j) = counts g C j := by
  unfold counts
  congr 1
  refine filter_congr fun e he ↦ ?_
  rw [full hc g e he]
  exact ⟨Sum.inr.inj,congrArg Sum.inr⟩

theorem left (hc : C ∈ 𝓑) (g : α → ι) (x : α) :
    counts (tag g (support 𝓑)) C (.inl x) = 0 := by
  unfold counts
  rw [card_eq_zero,filter_eq_empty_iff]
  intro e he
  rw [full hc g e he]
  simp

theorem transfer (hc : C ∈ 𝓑) (hd : D ∈ 𝓑) (g : α → ι) {i j : ι}
    (s : Step (counts (tag g (support 𝓑)) C) (counts (tag g (support 𝓑)) D)
      (.inr i) (.inr j)) : Step (counts g C) (counts g D) i j := by
  intro k
  simpa only [right hc,right hd,Sum.inr.injEq] using s (.inr k)

theorem project (merge : Merge 𝓑 cost (α ⊕ ι)) (val : Valued 𝓑 cost)
    (g : α → ι) : Projected 𝓑 cost (counts g) := by
  intro C hc D hd i lt
  have h := merged merge val g (support 𝓑)
  rw [← right hc,← right hd] at lt
  obtain ⟨j,gt,C',hc',D',hd',sc,sd,le⟩ := h C hc D hd (.inr i) lt
  cases j with
  | inl x =>
    rw [left hc,left hd] at gt
    exact (Nat.lt_irrefl _ gt).elim
  | inr j =>
    rw [right hc,right hd] at gt
    exact ⟨j,gt,C',hc',D',hd',transfer hc hc' g sc,transfer hd hd' g sd,le⟩

end EF.Push
