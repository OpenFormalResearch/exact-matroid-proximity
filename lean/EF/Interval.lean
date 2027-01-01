module
public import EF.IntervalSets

/-! Every sublevel set of a valuated family contains an intermediate
base at every integer distance between two of its members. -/
@[expose] public section
namespace EF
open Finset
universe u v
variable {α : Type u} [DecidableEq α]
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}

theorem Valued.interpolate {B C : Finset α} {t : Γ} {d : ℕ}
    (val : Valued 𝓑 cost) (hb : B ∈ 𝓑) (hc : C ∈ 𝓑)
    (cb : cost B ≤ t) (cc : cost C ≤ t) (hd : d ≤ (C \ B).card) :
    ∃ D ∈ 𝓑, B ∩ C ⊆ D ∧ D ⊆ B ∪ C ∧ (D \ B).card = d ∧ cost D ≤ t := by
  by_cases zero : d = 0
  · exact ⟨B,hb,inter_subset_left,subset_union_left,by simp [zero],cb⟩
  by_cases full : d = (C \ B).card
  · exact ⟨C,hc,inter_subset_right,subset_union_right,full.symm,cc⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C \ B).card by omega)
  obtain ⟨y,hy,hc',hb',sum⟩ := val C hc B hb x hx
  by_cases ok : cost (insert y (C.erase x)) ≤ t
  · have dec := Interval.down hx hy
    have next : d ≤ (insert y (C.erase x) \ B).card := by omega
    obtain ⟨D,hD,lo,hi,dist,price⟩ := Valued.interpolate val hb hc' cb ok next
    refine ⟨D,hD,?_,?_,dist,price⟩
    · rw [inter_comm] at lo ⊢
      exact (Interval.fixed hx y).trans lo
    rw [union_comm] at hi ⊢
    exact hi.trans (Interval.allowed hy x)
  have ok' : cost (insert x (B.erase y)) ≤ t := by
    by_contra! over
    have lt := add_lt_add (cc.trans_lt (lt_of_not_ge ok)) (cb.trans_lt over)
    exact lt.not_ge sum
  have dec := Interval.up hx (mem_sdiff.mp hy).2
  have next : d - 1 ≤ (C \ insert x (B.erase y)).card := by omega
  obtain ⟨D,hD,lo,hi,dist,price⟩ := Valued.interpolate val hb' hc ok' cc next
  refine ⟨D,hD,(Interval.fixed hy x).trans lo,hi.trans (Interval.allowed hx y),?_,price⟩
  have eq := Interval.advance hx hy lo hi
  omega
termination_by (C \ B).card
decreasing_by all_goals omega

end EF
