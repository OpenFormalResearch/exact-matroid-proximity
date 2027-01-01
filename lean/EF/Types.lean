module
public import EF.Main

/-! Integer column types in a bounded box, allowing empty fibres and
including boundary values at both ends of each coordinate interval. -/
@[expose] public section
namespace EF
open Finset
universe u w

abbrev Box (δ : Type w) (Δ : ℕ) := δ → Fin (2 * Δ + 1)

variable {α : Type u} {δ : Type w} {Δ : ℕ}

def decode (i : Box δ Δ) (a : δ) : ℤ := ((i a).val : ℤ) - (Δ : ℤ)

theorem boxCard [Fintype δ] [DecidableEq δ] (Δ : ℕ) :
    Fintype.card (Box δ Δ) = (2 * Δ + 1) ^ Fintype.card δ := by
  unfold Box
  rw [Fintype.card_fun,Fintype.card_fin]

theorem decodeBound (i j : Box δ Δ) (a : δ) :
    |decode i a - decode j a| ≤ ((2 * Δ : ℕ) : ℤ) := by
  have hi := (i a).isLt
  have hj := (j a).isLt
  rw [abs_le,decode,decode]
  omega

theorem decode_injective : Function.Injective (decode (δ := δ) (Δ := Δ)) := by
  intro i j eq
  funext a
  have e := congrFun eq a
  unfold decode at e
  apply Fin.ext
  omega

theorem decode_exists {w : δ → ℤ} (bd : ∀ a, |w a| ≤ (Δ : ℤ)) :
    ∃ i : Box δ Δ, w = decode i := by
  let i : Box δ Δ := fun a ↦ ⟨(w a + Δ).toNat,by
    have b := abs_le.mp (bd a)
    omega⟩
  refine ⟨i,?_⟩
  funext a
  have b := abs_le.mp (bd a)
  simp only [decode,i]
  omega

theorem typeParts [DecidableEq α] [Fintype δ] [DecidableEq δ]
    {W : α → δ → ℤ} {T : Finset α} (bd : ∀ e ∈ T, ∀ a, |W e a| ≤ (Δ : ℤ)) :
    ∃ X : Box δ Δ → Finset α, Parts T X ∧ ∀ i, ∀ e ∈ X i, W e = decode i := by
  classical
  let X := fun i : Box δ Δ ↦ T.filter fun e ↦ W e = decode i
  have value (i) : ∀ e ∈ X i, W e = decode i := fun _ h ↦ (mem_filter.mp h).2
  refine ⟨X,⟨?_,?_⟩,value⟩
  · ext e
    constructor
    · intro he
      obtain ⟨i,_,h⟩ := mem_biUnion.mp he
      exact (mem_filter.mp h).1
    intro he
    obtain ⟨i,eq⟩ := decode_exists (bd e he)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨he,eq⟩⟩
  intro i j ne
  exact disjoint_left.mpr fun e hi hj ↦
    ne (decode_injective ((value i e hi).symm.trans (value j e hj)))

end EF
