module
public import EF.Count

/-! Start with one distinct label per element. A symmetric exchange
between family members is then a unit transfer between these labels. -/
@[expose] public section
namespace EF.Push
open Finset
universe u v w
variable {α : Type u} {ι : Type w} [DecidableEq ι]
  {C : Finset α} {x y : α}

variable [DecidableEq α]

theorem count_insert (g : α → ι) (hx : x ∉ C) (k : ι) :
    counts g (insert x C) k = counts g C k + (if k = g x then 1 else 0) := by
  simp only [counts,card_filter,sum_insert hx]
  rw [add_comm]
  exact congrArg (_ + ·) (if_congr eq_comm rfl rfl)

theorem swap (g : α → ι) (hx : x ∈ C) (hy : y ∉ C) :
    Step (counts g C) (counts g (insert y (C.erase x))) (g x) (g y) := by
  intro k
  have hx' := count_insert g (notMem_erase x C) k
  rw [insert_erase hx] at hx'
  have hy' : y ∉ C.erase x := fun h ↦ hy (mem_erase.mp h).2
  rw [count_insert g hy',hx']
  omega

abbrev raw (ι : Type w) : α → α ⊕ ι := Sum.inl

theorem own (C : Finset α) (x : α) :
    counts (raw ι) C (.inl x) = if x ∈ C then 1 else 0 := by
  simp [counts,raw,card_filter]

theorem absent (C : Finset α) (j : ι) : counts (raw ι) C (.inr j) = 0 := by
  simp [counts,raw]

variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}

theorem start (val : Valued 𝓑 cost) : Projected 𝓑 cost (counts (raw ι)) := by
  intro C hc D hd i lt
  cases i with
  | inr j => rw [absent,absent] at lt; exact (Nat.lt_irrefl _ lt).elim
  | inl x =>
    rw [own,own] at lt
    have hx : x ∈ C \ D := by
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · by_contra out
        rw [ite_eq_right out] at lt
        omega
      intro mem
      rw [ite_eq_left mem] at lt
      split_ifs at lt <;> omega
    obtain ⟨y,hy,hc',hd',le⟩ := val C hc D hd x hx
    obtain ⟨cx,dx⟩ := mem_sdiff.mp hx
    obtain ⟨dy,cy⟩ := mem_sdiff.mp hy
    refine ⟨.inl y,?_,_,hc',_,hd',swap (raw ι) cx cy,swap (raw ι) dy dx,le⟩
    rw [own,own,ite_eq_right cy,ite_eq_left dy]
    exact Nat.zero_lt_one

end EF.Push
