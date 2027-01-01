module
public import EF.WalkStep

@[expose] public section
noncomputable section
namespace EF.LP.Walk
open Finset
universe u v
variable {α : Type u} [DecidableEq α] [Fintype α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {w : α → δ → ℤ} {s : δ → ℤ} {A B : Finset α} {D n : ℕ} {p : ℕ → Finset α}

/-- p[0], ..., p[n] are the points of the trace. Every step is a
steepest step in the remaining Boolean interval on the same fibre. -/
structure Trace (𝓑 : Finset (Finset α)) (c : Finset α → ℝ)
    (w : α → δ → ℤ) (s : δ → ℤ) (D : ℕ) (A B : Finset α)
    (n : ℕ) (p : ℕ → Finset α) : Prop where
  start : p 0 = A
  finish : p n = B
  legal : ∀ i ≤ n, p i ∈ 𝓑 ∧ hits w s (p i)
  first : ∀ i < n, First 𝓑 c w s (p i) (p (i+1)) B
  small : ∀ i < n, len (p i) (p (i+1)) ≤ bound 𝓑 w D

theorem trace {A : Finset α} (val : Valued 𝓑 c) (D : ℕ)
    (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    (ha : A ∈ 𝓑) (hb : B ∈ 𝓑) (ea : hits w s A) (eb : hits w s B) :
    ∃ n p, Trace 𝓑 c w s D A B n p := by
  by_cases ab : A = B
  · exact ⟨0,fun _ => A,rfl,ab,fun _ _ => ⟨ha,ea⟩,by simp,by simp⟩
  obtain ⟨Z,h,short⟩ := firstStep val D diam ha hb ea eb ab
  obtain ⟨n,p,t⟩ := trace val D diam h.member hb h.exact eb
  let q : ℕ → Finset α := fun i => Nat.casesOn (motive := fun _ => Finset α) i A p
  refine ⟨n+1,q,rfl,t.finish,?_,?_,?_⟩
  · rintro (_|i) le
    · exact ⟨ha,ea⟩
    exact t.legal i (by omega)
  · rintro (_|i) lt
    · change First 𝓑 c w s A (p 0) B
      rwa [t.start]
    exact t.first i (by omega)
  rintro (_|i) lt
  · change len A (p 0) ≤ _
    rwa [t.start]
  exact t.small i (by omega)
termination_by steps A B
decreasing_by exact progress h.between h.move

namespace Trace

variable (t : Trace 𝓑 c w s D A B n p)
include t

theorem along {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : Between (p i) (p j) B := by
  induction j,ij using Nat.le_induction with
  | base => simp [Between,self]
  | succ j _ ih =>
    exact ((ih (by omega)).right (t.first j jn).between).1

theorem between {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) (kn : k ≤ n) :
    Between (p i) (p j) (p k) :=
  ((t.along ij (jk.trans kn)).right (t.along jk kn)).2

theorem nested {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) (kn : k ≤ n) :
    p i ∩ p k ⊆ p j ∧ p j ⊆ p i ∪ p k :=
  between_iff.mp (t.between ij jk kn)

theorem separate {i j : ℕ} (ij : i < j) (jn : j ≤ n) : p i ≠ p j := by
  have h := t.between (Nat.le_succ i) ij jn
  have pos := positive (t.first i (lt_of_lt_of_le ij jn)).move
  have nn : 0 ≤ len (p (i+1)) (p j) := Nat.cast_nonneg _
  intro e
  have z : len (p i) (p j) = 0 := by rw [e,self]
  unfold Between at h
  linarith

theorem length {j : ℕ} (jn : j ≤ n) :
    (∑ i ∈ range j, len (p i) (p (i+1))) = len A (p j) := by
  induction j with
  | zero => simp [t.start,self]
  | succ j ih =>
    have h := t.between (Nat.zero_le j) (Nat.le_succ j) jn
    rw [sum_range_succ,ih (by omega)]
    rw [t.start] at h
    exact h

theorem monotone {i j : ℕ} (ij : i ≤ j) (jn : j < n) :
    slope c (p i) (p (i+1)) ≤ slope c (p j) (p (j+1)) := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have f := t.first (j+1) jn
    exact (ih (by omega)).trans ((t.first j (by omega)).future
      f.member f.exact f.between f.move)

end Trace
end EF.LP.Walk
end
