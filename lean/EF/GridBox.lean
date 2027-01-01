module
public import EF.GridPin

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
open scoped Classical
universe u v
variable {ι : Type u} [DecidableEq ι] {α : Type v} [Fintype α] [DecidableEq α]
variable {F : Finset (Finset α)} {l : ι → ℤ} {g : α → ι}
variable {p q : ↥F → ℝ} {i : ι} {e : α}

theorem unit_mean (hp : Prob p) (hq : Prob q)
    (fixed : ∀ a, ¬varies p a → marginal q a = marginal p a)
    (single : ∀ a b, varies p a → varies p b → g a = g b → a = b)
    (u : varies p e) (ge : g e = i) (A : ↥F) (pa : 0 < p A) (ea : e ∉ A.val) (l : ι → ℤ) :
    mean l g q i = (point l g A.val i : ℝ) + marginal q e := by
  let T := univ.filter (fun a => g a = i)
  have et : e ∈ T := mem_filter.mpr ⟨mem_univ _,ge⟩
  have decomp (a) (ha : a ∈ T) :
      marginal q a = inc A.val a + (if a = e then marginal q e else 0) := by
    by_cases ae : a = e
    · subst a
      simp [inc,ea]
    have nv : ¬varies p a := fun h => ae (single a e h u ((mem_filter.mp ha).2.trans ge.symm))
    rw [ite_eq_right ae,add_zero,fixed a nv,Distance.constant hp pa nv]
  rw [mean_eq hq,sum_congr rfl decomp,sum_add_distrib,counter,point,Int.cast_add,
    Int.cast_natCast,add_assoc]
  simp [et]

theorem fixed_box (hp : Prob p) (hq : Prob q) (l : ι → ℤ)
    (fixed : ∀ a, ¬varies p a → marginal q a = marginal p a)
    (single : ∀ a b, varies p a → varies p b → g a = g b → a = b) :
    Box (mean l g p) (mean l g q) := by
  intro i k
  by_cases v : ∃ e, varies p e ∧ g e = i
  · obtain ⟨e,u,ge⟩ := v
    have witness := u
    obtain ⟨_,A,_,pa,_,ea⟩ := witness
    rw [unit_mean hp hp (fun _ _ => rfl) single u ge A pa ea l,
      unit_mean hp hq fixed single u ge A pa ea l]
    obtain ⟨a,b⟩ := varying_box hp u
    obtain ⟨d,f⟩ := Distance.box hq e
    exact unit_box (n := point l g A.val i) (by linarith) (by linarith)
      (by linarith) (by linarith) k
  have same : mean l g q i = mean l g p i := by
    rw [mean_eq hq,mean_eq hp]
    exact congrArg (_ + ·) (sum_congr rfl fun a ha =>
      fixed a (fun u => v ⟨a,u,(mem_filter.mp ha).2⟩))
  rw [same]
  exact ⟨id,id⟩

end EF.Grid
end
