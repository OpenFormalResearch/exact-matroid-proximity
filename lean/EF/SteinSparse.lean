module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sparse coefficients in a box section

With d rational linear equations, a feasible point of a finite box
section can be chosen with at most d fractional coordinates. The proof
repeatedly follows a kernel vector to the first boundary it meets.
-/
@[expose] public section
namespace EF.Stein
open Finset
open scoped Classical
universe u v
variable {β : Type u} {δ : Type v}

def Box (s : Finset β) (w : β → ℚ) : Prop := ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1

def frac (s : Finset β) (w : β → ℚ) : Finset β :=
  s.filter fun x ↦ 0 < w x ∧ w x < 1

variable {s : Finset β} {w z : β → ℚ}

theorem relation [Fintype δ] (v : β → δ → ℚ) (F : Finset β)
    (big : Fintype.card δ < F.card) :
    ∃ z : β → ℚ, (∃ x ∈ F, z x ≠ 0) ∧ (∀ x ∉ F, z x = 0) ∧
      ∀ a, ∑ x ∈ F, z x * v x a = 0 := by
  have dep : ¬ LinearIndependent ℚ (fun x : F ↦ v x) := by
    intro lin
    have le := lin.fintype_card_le_finrank
    rw [Fintype.card_coe,Module.finrank_pi] at le
    exact big.not_ge le
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  let z : β → ℚ := fun x ↦ if hx : x ∈ F then g ⟨x,hx⟩ else 0
  have val (x : F) : z x = g x := dite_eq_left x.property
  refine ⟨z,⟨i,i.property,(val i).symm ▸ hi⟩,fun x hx ↦ dite_eq_right hx,?_⟩
  intro a
  have eq := congrFun hg a
  rw [Finset.sum_apply a univ (fun j : F ↦ g j • v j)] at eq
  rw [← sum_coe_sort]
  simp only [val]
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using eq

/-- The first boundary time in a nonzero scalar direction. -/
def stop (x d : ℚ) : ℚ := if 0 < d then (1-x)/d else x/(-d)

theorem stop_spec {x d : ℚ} (hx : 0 < x ∧ x < 1) (hd : d ≠ 0) :
    0 < stop x d ∧
    (x + stop x d * d = 0 ∨ x + stop x d * d = 1) ∧
    ∀ t : ℚ, 0 ≤ t → t ≤ stop x d → 0 ≤ x + t*d ∧ x + t*d ≤ 1 := by
  by_cases h : 0 < d
  · rw [stop,ite_eq_left h]
    refine ⟨div_pos (sub_pos.mpr hx.2) h,Or.inr ?_,?_⟩
    · rw [div_mul_cancel₀ _ hd]
      ring
    intro t ht le
    exact ⟨add_nonneg hx.1.le (mul_nonneg ht h.le),
      by linarith only [(le_div_iff₀ h).mp le]⟩
  have neg : 0 < -d := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hd)
  rw [stop,ite_eq_right h]
  refine ⟨div_pos hx.1 neg,Or.inl ?_,?_⟩
  · have e := div_mul_cancel₀ x neg.ne'
    rw [mul_neg] at e
    linarith only [e]
  intro t ht le
  have u := (le_div_iff₀ neg).mp le
  have l := mul_nonneg ht neg.le
  constructor <;> linarith only [u,l,hx.2]

theorem move (box : Box s w) (nz : ∃ x ∈ frac s w, z x ≠ 0)
    (supp : ∀ x ∉ frac s w, z x = 0) :
    ∃ t : ℚ, Box s (fun x ↦ w x + t*z x) ∧
      (frac s (fun x ↦ w x + t*z x)).card < (frac s w).card := by
  let live := s.filter fun x ↦ z x ≠ 0
  have ne : live.Nonempty := by
    obtain ⟨x,hx,hz⟩ := nz
    exact ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,hz⟩⟩
  have act (x : β) (h : z x ≠ 0) : x ∈ frac s w :=
    by_contra fun h' ↦ h (supp x h')
  obtain ⟨a,ha,first⟩ := live.exists_min_image (fun x ↦ stop (w x) (z x)) ne
  have za := (mem_filter.mp ha).2
  have af := act a za
  obtain ⟨pos,hit,_⟩ := stop_spec (mem_filter.mp af).2 za
  let t := stop (w a) (z a)
  let u : β → ℚ := fun x ↦ w x + t*z x
  refine ⟨t,?_,?_⟩
  · intro x hx
    by_cases h : z x = 0
    · simpa only [h,mul_zero,add_zero] using box x hx
    exact (stop_spec (mem_filter.mp (act x h)).2 h).2.2 _ pos.le
      (first x (mem_filter.mpr ⟨hx,h⟩))
  have sub : frac s u ⊆ frac s w := by
    intro x hx
    by_contra hn
    have eq : u x = w x := by simp [u,supp x hn]
    have h := mem_filter.mp hx
    exact hn (mem_filter.mpr ⟨h.1,by rw [← eq]; exact h.2⟩)
  refine card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨a,af,?_⟩)
  intro h
  have hh : 0 < u a ∧ u a < 1 := (mem_filter.mp h).2
  exact hit.elim (fun e ↦ hh.1.ne' e) (fun e ↦ hh.2.ne e)

/-- Sparse preservation of all prescribed sums. -/
theorem thin [Fintype δ] (v : β → δ → ℚ) (s : Finset β) (w : β → ℚ) (box : Box s w) :
    ∃ u : β → ℚ, Box s u ∧ (frac s u).card ≤ Fintype.card δ ∧
      ∀ a, ∑ x ∈ s, u x * v x a = ∑ x ∈ s, w x * v x a := by
  by_cases small : (frac s w).card ≤ Fintype.card δ
  · exact ⟨w,box,small,fun _ ↦ rfl⟩
  obtain ⟨z,nz,supp,vanish⟩ := relation v (frac s w) (lt_of_not_ge small)
  obtain ⟨t,b,dec⟩ := move box nz supp
  obtain ⟨u,bu,sparse,keep⟩ := thin v s (fun x ↦ w x + t*z x) b
  refine ⟨u,bu,sparse,fun a ↦ (keep a).trans ?_⟩
  have hz : ∑ x ∈ s, z x * v x a = 0 := by
    rw [← sum_subset (show frac s w ⊆ s from filter_subset _ _)
      (fun x _ hn ↦ by rw [supp x hn,zero_mul])]
    exact vanish a
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,hz,mul_zero,add_zero]
termination_by (frac s w).card
decreasing_by exact dec

end EF.Stein
end
