module
public import EF.WalkTrace

@[expose] public section
noncomputable section
namespace EF.LP.Walk
open Finset
universe u v
variable {α : Type u} [DecidableEq α] [Fintype α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {w : α → δ → ℤ} {s : δ → ℤ} {A B : Finset α} {D n : ℕ} {p : ℕ → Finset α}

namespace Trace

variable (t : Trace 𝓑 c w s D A B n p)
include t

theorem upper {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) (kn : k < n) :
    c (p j) - c (p i) ≤ slope c (p k) (p (k+1)) * len (p i) (p j) := by
  induction j,ij using Nat.le_induction with
  | base => simp [self]
  | succ j le ih =>
    have next := t.between le (Nat.le_succ j) (by omega)
    have cmp := mul_le_mul_of_nonneg_right (t.monotone (show j ≤ k by omega) kn)
      (positive (t.first j (by omega)).move).le
    rw [slope_eq c (t.first j (by omega)).move] at cmp
    rw [← next,mul_add]
    linarith only [ih (by omega),cmp]

theorem lower {j k : ℕ} (jk : j < k) (kn : k ≤ n) :
    slope c (p j) (p (j+1)) * len (p j) (p k) ≤ c (p k) - c (p j) :=
  (le_div_iff₀ (positive (t.separate jk kn))).mp
    ((t.first j (by omega)).minimum (p k) (t.legal k kn).1 (t.legal k kn).2
      (t.along jk.le kn) (t.separate jk kn))

/-- Every intermediate value lies below the chord in arc-length
coordinates, including for every subpath. -/
theorem chord {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) (kn : k ≤ n) :
    len (p i) (p k) * c (p j) ≤
      len (p j) (p k) * c (p i) + len (p i) (p j) * c (p k) := by
  rcases jk.eq_or_lt with e|lt
  · subst k
    simp [self]
  have l := mul_le_mul_of_nonneg_left (t.upper ij (le_refl j) (lt_of_lt_of_le lt kn))
    (show 0 ≤ len (p j) (p k) from Nat.cast_nonneg _)
  have r := mul_le_mul_of_nonneg_left (t.lower lt kn)
    (show 0 ≤ len (p i) (p j) from Nat.cast_nonneg _)
  rw [← t.between ij jk kn]
  linarith only [l,r]

theorem sublevel {a : ℝ} (lo : c A ≤ a) (hi : c B ≤ a) (j : ℕ) (jn : j ≤ n) :
    c (p j) ≤ a := by
  by_cases z : n = 0
  · rw [show j = 0 by omega,t.start]
    exact lo
  have pos := positive (t.separate (show 0 < n by omega) le_rfl)
  have chord := t.chord (Nat.zero_le j) jn le_rfl
  have h := t.between (Nat.zero_le j) jn le_rfl
  rw [t.start,t.finish] at pos chord
  unfold Between at h
  rw [t.start,t.finish] at h
  apply le_of_mul_le_mul_left _ pos
  refine chord.trans ?_
  rw [← h,add_mul,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg _))

theorem decreasing (best : ∀ C ∈ 𝓑, hits w s C → c B ≤ c C)
    {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : c (p j) ≤ c (p i) := by
  have lo (k) (kn : k ≤ n) : c B ≤ c (p k) := best _ (t.legal k kn).1 (t.legal k kn).2
  rcases jn.eq_or_lt with e|lt
  · subst j
    rw [t.finish]
    exact lo i ij
  have h := t.lower lt le_rfl
  rw [t.finish] at h
  have pos := positive (t.separate lt le_rfl)
  rw [t.finish] at pos
  have sign : slope c (p j) (p (j+1)) ≤ 0 := by
    apply le_of_mul_le_mul_right _ pos
    rw [zero_mul]
    exact h.trans (sub_nonpos.mpr (lo j jn))
  exact sub_nonpos.mp ((t.upper ij (le_refl j) lt).trans
    (mul_nonpos_of_nonpos_of_nonneg sign (Nat.cast_nonneg _)))

theorem optimal (lo : ∀ C ∈ 𝓑, hits w s C → c A ≤ c C)
    (hi : ∀ C ∈ 𝓑, hits w s C → c B ≤ c C) (j : ℕ) (jn : j ≤ n) :
    c (p j) = c A := by
  have up := t.decreasing hi (Nat.zero_le j) jn
  rw [t.start] at up
  exact le_antisymm up (lo _ (t.legal j jn).1 (t.legal j jn).2)

end Trace
end EF.LP.Walk
end
