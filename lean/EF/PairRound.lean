module
public import EF.Segment
public import EF.Rounding

@[expose] public section
open Finset
open scoped Classical
namespace EF.Mix
universe u w z v
variable {α : Type u} [DecidableEq α] {A B : Finset α}
variable {ι : Type w} {κ : Type z} [Fintype ι] [Fintype κ]
variable {β : Type v} [Fintype β]
variable {𝓑 : Finset (Finset α)} {cost : Finset α → ℝ}
variable {X : ι → Finset α} {Y : κ → Finset α}

theorem keep_mean (C : β → Finset α) (Y : Finset α) (p : β → ℝ) (unit : ∑ t, p t = 1)
    (n : ℕ) (hn : n ≤ Y.card) (mean : ∑ t, p t * (Y \ C t).card = (n : ℝ)) :
    ∑ t, p t * (C t ∩ Y).card = ((Y.card - n : ℕ) : ℝ) := by
  have eq (t) : ((C t ∩ Y).card : ℝ) = (Y.card : ℝ) - (Y \ C t).card := by
    rw [inter_comm,eq_sub_iff_add_eq,add_comm,← Nat.cast_add,card_sdiff_add_card_inter]
  simp_rw [eq,mul_sub]
  rw [sum_sub_distrib,mean,← sum_mul,unit,one_mul,Nat.cast_sub hn]

theorem round (val : Valued 𝓑 cost)
    (px : Parts (A \ B) X) (py : Parts (B \ A) Y)
    (C : β → Finset α) (hc : ∀ t, C t ∈ 𝓑) (each : ∀ t, Between A B (C t))
    (p : β → ℝ) (nn : ∀ t, 0 ≤ p t) (unit : ∑ t, p t = 1)
    (r : ι → ℕ) (s : κ → ℕ) (bound : ∀ j, s j ≤ (Y j).card)
    (rows : ∀ i, ∑ t, p t * (C t ∩ X i).card = (r i : ℝ))
    (cols : ∀ j, ∑ t, p t * (Y j \ C t).card = (s j : ℝ)) :
    ∃ D ∈ 𝓑, Between A B D ∧ (∀ i, (D ∩ X i).card = r i) ∧
      (∀ j, (Y j \ D).card = s j) ∧ cost D ≤ ∑ t, p t * cost (C t) := by
  let q : Option (ι ⊕ κ) → ℕ := fun o => match o with
    | none => (A ∩ B).card
    | some (.inl i) => r i
    | some (.inr j) => (Y j).card - s j
  have mean (i : Option (ι ⊕ κ)) :
      ∑ t, p t * ((C t).filter fun e => label X Y e = i).card = (q i : ℝ) := by
    cases i with
    | none =>
      simp_rw [fun t => shared px py (each t)]
      rw [← sum_mul,unit,one_mul]
    | some i =>
      simp_rw [fun t => fibers px py (C t) i]
      cases i with
      | inl i => exact rows i
      | inr j => exact keep_mean C (Y j) p unit (s j) (bound j) (cols j)
  have inside (t) : C t ∈ window 𝓑 A B := mem_filter.mpr ⟨hc t,each t⟩
  obtain ⟨D,m,eq,price⟩ := (val.window A B).round (label X Y) C inside p nn unit q mean
  obtain ⟨hd,bt⟩ := mem_filter.mp m
  refine ⟨D,hd,bt,?_,?_,price⟩
  · intro i
    have e := eq (.some (.inl i))
    rw [fibers px py] at e
    exact e
  intro j
  have e := eq (.some (.inr j))
  rw [fibers px py] at e
  change (D ∩ Y j).card = (Y j).card - s j at e
  rw [inter_comm] at e
  have k := card_sdiff_add_card_inter (Y j) D
  have := bound j
  omega

end EF.Mix
