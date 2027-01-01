module
public import EF.GridRank

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset
open scoped Classical
universe u v z

theorem residual (q k L : ℕ) (hk : 0 < k) (hL : 0 < L) :
    L * (q + k - 1) - k = L * q + (L-1) * (k-1) - 1 := by
  cases k with
  | zero => omega
  | succ k =>
    cases L with
    | zero => omega
    | succ L =>
      rw [Nat.add_sub_assoc (show 1 ≤ k.succ by omega),
        Nat.succ_sub_one,Nat.succ_sub_one,Nat.mul_add,Nat.succ_mul L k]
      omega

theorem radius_mono {r m T N : ℕ} (rank : r ≤ m) (labels : T ≤ N) (D d : ℕ) :
    LP.effectiveRadius r T D d ≤ LP.effectiveRadius m N D d := by
  by_cases z : r = 0
  · simp [LP.effectiveRadius,z]
  have p : m ≠ 0 := by omega
  have h : (2*r*D+1)^r ≤ (2*m*D+1)^m :=
    (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 rank)) 1) _).trans
        (Nat.pow_le_pow_right (by omega) rank)
  have k : (r+1)/2+d ≤ (m+1)/2+d := by omega
  have t : T*(T-1) ≤ N*(N-1) := Nat.mul_le_mul labels (Nat.sub_le_sub_right labels 1)
  unfold LP.effectiveRadius
  rw [ite_eq_right z,ite_eq_right p]
  unfold LP.sharpRadius
  dsimp only
  rw [residual _ _ _ (by omega) (by positivity),residual _ _ _ (by omega) (by positivity)]
  exact Nat.add_le_add rank (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right
    (Nat.add_le_add (Nat.mul_le_mul h t)
      (Nat.mul_le_mul (Nat.sub_le_sub_right h _) (Nat.sub_le_sub_right k _))) _))

variable {ι : Type u} [Fintype ι] {α : Type v} {δ : Type z} [Fintype δ]

/-- The same parameters work in all slot truncations. -/
def radius (X : Set (ι → ℤ)) (w : ι → δ → ℤ) (D d : ℕ) :=
  LP.effectiveRadius (rank X w) (univ.image w).card D d

def bound (X : Set (ι → ℤ)) (w : ι → δ → ℤ) (D : ℕ) : ℝ :=
  2 * (radius X w D 0 : ℝ) + 2 * ((rank X w : ℝ) + 1)

variable [DecidableEq ι] [Fintype α] [DecidableEq α]

theorem radius_lift (X : Set (ι → ℤ)) (l : ι → ℤ) (g : α → ι) (w : ι → δ → ℤ)
    (D d : ℕ) :
    LP.dictionaryRadius (family X l g) (w ∘ g) D d ≤ radius X w D d := by
  refine radius_mono (rank_lift X l g w) (card_le_card ?_) _ _
  intro x h
  obtain ⟨e,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨g e,mem_univ _,rfl⟩

theorem bound_lift (X : Set (ι → ℤ)) (l : ι → ℤ) (g : α → ι) (w : ι → δ → ℤ)
    (D : ℕ) : LP.Walk.bound (family X l g) (w ∘ g) D ≤ bound X w D :=
  add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (radius_lift X l g w D 0)) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr (rank_lift X l g w)) _)
      (by norm_num))

end EF.Grid
end
