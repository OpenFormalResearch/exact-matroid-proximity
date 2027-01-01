module
public import X09Targets
public import EF.GridBound

@[expose] public section
noncomputable section
namespace X09
open Finset
open scoped Classical
universe u v

/-- The subtraction in the sharp radius is natural subtraction.  Keeping
one unit of slack also covers the extra term in the path step bound. -/
theorem grid_slack (m Δ d : ℕ) :
    EF.LP.effectiveRadius m (T m Δ) (2 * Δ) d + m + 1 ≤
      P m Δ + 2 * L m Δ * d := by
  have ht : 0 < T m Δ := by unfold T; positivity
  have hl : 0 < L m Δ := by unfold L; positivity
  have tt : T m Δ * (T m Δ - 1) + 1 ≤ (T m Δ)^2 := by
    rw [sq, Nat.mul_sub, mul_one]
    have q := Nat.mul_le_mul_left (T m Δ) ht
    omega
  let k := (m + 1) / 2 + d
  let z := T m Δ * (T m Δ - 1) + k - 1
  have sz : z + 1 ≤ (T m Δ)^2 + m + d := by unfold z k; omega
  have mul := Nat.mul_le_mul_left (L m Δ) sz
  rw [Nat.mul_add, mul_one, Nat.mul_add _ _ d] at mul
  have base : (2*m*(2*Δ)+1)^m = L m Δ := by unfold L; ring
  have big : EF.LP.effectiveRadius m (T m Δ) (2 * Δ) d ≤
      m + 2 * (L m Δ * z) := by
    unfold EF.LP.effectiveRadius
    split
    · exact Nat.zero_le _
    unfold EF.LP.sharpRadius
    dsimp only
    rw [base]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) m
  unfold P
  rw [mul_assoc 2, mul_assoc 2]
  omega

variable {ι : Type u} {δ : Type v}

theorem grid_diam (w : ι → δ → ℤ) (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) :
    ∀ i j a, |w i a - w j a| ≤ ((2 * Δ : ℕ) : ℤ) := by
  intro i j a
  have hi := abs_le.mp (bd i a)
  have hj := abs_le.mp (bd j a)
  rw [abs_le]
  omega

variable [Fintype ι] [Fintype δ]

theorem grid_labels (w : ι → δ → ℤ) (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) :
    (univ.image w).card ≤ T (Fintype.card δ) Δ := by
  let u : Finset (δ → ℤ) := univ.image (EF.decode (δ := δ) (Δ := Δ))
  have h : univ.image w ⊆ u := by
    intro v hv
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    obtain ⟨i,eq⟩ := EF.decode_exists (bd e)
    exact mem_image.mpr ⟨i,mem_univ _,eq.symm⟩
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_univ, EF.boxCard]
  exact le_rfl

theorem grid_radius_slack (X : Set (ι → ℤ)) (w : ι → δ → ℤ) (Δ d : ℕ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) :
    EF.Grid.radius X w (2 * Δ) d + EF.Grid.rank X w + 1 ≤
      P (Fintype.card δ) Δ + 2 * L (Fintype.card δ) Δ * d := by
  have rank := EF.Grid.rank_le X w
  have mono := EF.Grid.radius_mono rank (grid_labels w Δ bd) (2 * Δ) d
  exact (Nat.add_le_add_right (Nat.add_le_add mono rank) 1).trans (grid_slack _ _ _)

theorem grid_radius (X : Set (ι → ℤ)) (w : ι → δ → ℤ) (Δ d : ℕ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) :
    EF.Grid.radius X w (2 * Δ) d ≤
      P (Fintype.card δ) Δ + 2 * L (Fintype.card δ) Δ * d := by
  have h := grid_radius_slack X w Δ d bd
  omega

/-- Uniform path bound including effective rank zero. -/
theorem grid_bound (X : Set (ι → ℤ)) (w : ι → δ → ℤ) (Δ : ℕ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ)) :
    EF.Grid.bound X w (2 * Δ) ≤ (↑(2 * P (Fintype.card δ) Δ) : ℝ) := by
  have h := grid_radius_slack X w Δ 0 bd
  rw [mul_zero,add_zero,add_assoc] at h
  unfold EF.Grid.bound
  rw [← mul_add]
  exact_mod_cast Nat.mul_le_mul_left 2 h

end X09
end
