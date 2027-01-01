module
public import EF.Stein
public import Mathlib.Data.Fintype.EquivFin

/-!
# Permutation form of the Steinitz rearrangement

The nested prefix family records the entire ordering, even when some
vectors coincide. The next label is the one new member of the next set.
-/
@[expose] public section
namespace EF
open Finset
open scoped Classical
universe u v w
variable {β : Type u} {δ : Type v} [Fintype δ]

/-- Enumerate labelled prefixes by a genuine bijection. -/
theorem Stein.Prefixes.enumerate {G : Type w} [AddCommMonoid G]
    {s : Finset β} {P : ℕ → Finset β} (h : Stein.Prefixes s P) :
    ∃ e : Fin s.card ≃ ↥s, ∀ (g : β → G) (k : ℕ),
      ∑ i : Fin s.card with i.val < k, g (e i) = ∑ x ∈ P k, g x := by
  have pick (i : Fin s.card) : ∃ x : s, x.val ∈ P (i.val+1) ∧ x.val ∉ P i.val := by
    have lt : (P i.val).card < (P (i.val+1)).card := by
      rw [h.card i.val i.isLt.le,h.card (i.val+1) i.isLt]
      exact Nat.lt_succ_self _
    have ne : (P (i.val+1) \ P i.val).Nonempty :=
      sdiff_nonempty.mpr fun bad ↦ lt.not_ge (card_le_card bad)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨xin,xout⟩ := mem_sdiff.mp hx
    exact ⟨⟨x,h.sub _ xin⟩,xin,xout⟩
  choose f enter using pick
  have mem (i : Fin s.card) (k : ℕ) : (f i).val ∈ P k ↔ i.val < k := by
    constructor
    · intro hi
      exact lt_of_not_ge fun le ↦ (enter i).2 (h.mono _ _ le hi)
    exact fun lt ↦ h.mono _ _ lt (enter i).1
  have inj : Function.Injective f := by
    intro i j eq
    have h₁ := (mem j (i.val+1)).mp (eq ▸ (enter i).1)
    have h₂ := (mem i (j.val+1)).mp (eq.symm ▸ (enter j).1)
    exact Fin.ext (by omega)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_fin,Fintype.card_coe]⟩)
  refine ⟨e,fun g k ↦ sum_bij (fun i _ ↦ (e i).val) ?_ ?_ ?_ (fun _ _ ↦ rfl)⟩
  · exact fun i hi ↦ (mem i k).mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ eq ↦ e.injective (Subtype.ext eq)
  intro x hx
  obtain ⟨i,hi⟩ := e.surjective ⟨x,h.sub k hx⟩
  have eq : (e i).val = x := congrArg Subtype.val hi
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(mem i k).mp (show (e i).val ∈ P k by rwa [eq])⟩,eq⟩

theorem steinitzPermutation (v : β → δ → ℤ) (D : ℕ) (s : Finset β)
    (bd : ∀ x ∈ s, ∀ a, |v x a| ≤ (D:ℤ)) (zero : ∀ a, ∑ x ∈ s, v x a = 0) :
    ∃ e : Fin s.card ≃ ↥s, ∀ k : ℕ, ∀ a,
      |∑ i : Fin s.card with i.val < k, v (e i) a| ≤ ((Fintype.card δ*D:ℕ):ℤ) := by
  obtain ⟨P,h,b⟩ := steinitz v D s bd zero
  obtain ⟨e,eq⟩ := h.enumerate (G := ℤ)
  exact ⟨e,fun k a ↦ (eq (fun x ↦ v x a) k).symm ▸ b k a⟩

theorem steinitzRatPermutation (v : β → δ → ℚ) (D : ℚ) (s : Finset β)
    (dp : 0 ≤ D) (bd : ∀ x ∈ s, ∀ a, |v x a| ≤ D) (zero : ∀ a, ∑ x ∈ s, v x a = 0) :
    ∃ e : Fin s.card ≃ ↥s, ∀ k : ℕ, ∀ a,
      |∑ i : Fin s.card with i.val < k, v (e i) a| ≤ (Fintype.card δ:ℚ)*D := by
  obtain ⟨P,h,b⟩ := Stein.rational_prefixes v s dp bd zero
  obtain ⟨e,eq⟩ := h.enumerate (G := ℚ)
  exact ⟨e,fun k a ↦ (eq (fun x ↦ v x a) k).symm ▸ b k a⟩

end EF
end
