module
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace EF.Measure
universe u w z
variable {τ : Type u} [Fintype τ] {ι : Type w} {β : Type z} [Fintype β]

def avg (x f : τ → ℝ) : ℝ := ∑ t, x t * f t

theorem avg_const (x : τ → ℝ) (h : ∑ t, x t = 1) (r : ℝ) :
    avg x (fun _ => r) = r := by
  rw [avg, ← sum_mul,h,one_mul]

theorem avg_continuous (f : τ → ℝ) : Continuous (fun x : τ → ℝ => avg x f) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

def Fit (d : τ → ι → ℕ) (c : τ → ℝ) (q : ι → ℕ) (b : ℝ) (x : τ → ℝ) : Prop :=
  (∀ t, 0 ≤ x t) ∧ (∑ t, x t = 1) ∧
    (∀ i, avg x (fun t => (d t i : ℝ)) = (q i : ℝ)) ∧ avg x c ≤ b

variable {d : τ → ι → ℕ} {c : τ → ℝ} {q : ι → ℕ} {b : ℝ} {x : τ → ℝ}

theorem compact (d : τ → ι → ℕ) (c : τ → ℝ) (q : ι → ℕ) (b : ℝ) :
    IsCompact {x : τ → ℝ | Fit d c q b x} := by
  have closed : IsClosed {x : τ → ℝ | Fit d c q b x} := by
    change IsClosed ({x : τ → ℝ | ∀ t, 0 ≤ x t} ∩
      ({x | ∑ t, x t = 1} ∩
       ({x | ∀ i, avg x (fun t => (d t i : ℝ)) = (q i : ℝ)} ∩ {x | avg x c ≤ b})))
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le continuous_const (continuous_apply t)
    · exact isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (avg_continuous _) continuous_const
    · exact isClosed_le (avg_continuous _) continuous_const
  refine (isCompact_Icc (a := (0 : τ → ℝ)) (b := 1)).of_isClosed_subset closed ?_
  intro x hx
  obtain ⟨nn,unit,_⟩ := hx
  exact ⟨nn,fun t => (single_le_sum (fun j _ => nn j) (mem_univ t)).trans_eq unit⟩

theorem Fit.minimum (fit : Fit d c q b x) (h : τ → ℝ) :
    ∃ y, Fit d c q b y ∧ ∀ z, Fit d c q b z → avg y h ≤ avg z h := by
  obtain ⟨y,hy,low⟩ := (compact d c q b).exists_isMinOn ⟨x,fit⟩
    (avg_continuous h).continuousOn
  exact ⟨y,hy,fun _ hz => low hz⟩

theorem Fit.cheap (fit : Fit d c q b x) : ∃ t, 0 < x t ∧ c t ≤ b := by
  obtain ⟨nn,unit,_,price⟩ := fit
  by_contra no
  have low (t) (pos : 0 < x t) : b < c t := lt_of_not_ge fun h => no ⟨t,pos,h⟩
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (f := x) (s := univ)
    (by rw [unit]; exact one_ne_zero)
  have pos := lt_of_le_of_ne (nn a) ha.symm
  have lt : avg x (fun _ => b) < avg x c := by
    refine sum_lt_sum ?_ ⟨a,mem_univ _,mul_lt_mul_of_pos_left (low a pos) pos⟩
    intro t _
    rcases (nn t).eq_or_lt with z|h
    · simp [←z]
    exact mul_le_mul_of_nonneg_left (low t h).le h.le
  rw [avg_const _ unit] at lt
  exact lt.not_ge price

def pool [DecidableEq τ] (g : β → τ) (p : β → ℝ) (t : τ) : ℝ :=
  ∑ z, if g z = t then p z else 0

omit [Fintype τ] in
theorem pool_nonneg [DecidableEq τ] (g : β → τ) {p : β → ℝ} (nn : ∀ z, 0 ≤ p z) :
    ∀ t, 0 ≤ pool g p t := by
  intro t
  apply sum_nonneg
  intro z _
  split
  · exact nn z
  · exact le_rfl

theorem pooled [DecidableEq τ] (g : β → τ) (p : β → ℝ) (f : τ → ℝ) :
    avg (pool g p) f = ∑ z, p z * f (g z) := by
  unfold avg pool
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem pool_total [DecidableEq τ] (g : β → τ) (p : β → ℝ) :
    ∑ t, pool g p t = ∑ z, p z := by
  simpa [avg] using pooled g p (fun _ => 1)

end EF.Measure
end
