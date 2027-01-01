module
public import X09Polytope
public import EF.LPSensitivity

@[expose] public section
noncomputable section
namespace X09
open EF EF.LP Finset
universe u v
variable {α : Type u} [DecidableEq α] {δ : Type v}

/-- Marginals of optimal distributions. The extreme-point operator will
be applied to this set of vectors, not to the probability simplex. -/
def optimalMarginals (F : Finset (Finset α)) (cost : Finset α → ℝ)
    (w : α → δ → ℤ) (b : δ → ℝ) : Set (α → ℝ) :=
  {x | ∃ p : ↥F → ℝ, Optimal (col F w) (obj F cost) b p ∧ marginal p = x}

theorem marginal_vertex {F : Finset (Finset α)} {cost : Finset α → ℝ}
    {w : α → δ → ℤ} {b : δ → ℝ} {x : α → ℝ}
    (hx : x ∈ (optimalMarginals F cost w b).extremePoints ℝ) :
    ∃ p : ↥F → ℝ, Vertex cost w b p ∧ marginal p = x := by
  obtain ⟨p,hp,he⟩ := hx.1
  refine ⟨p, ⟨hp,?_⟩,he⟩
  intro q r hq hr mid
  have h : x ∈ openSegment ℝ (marginal q) (marginal r) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    rw [← he]
    funext e
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mid e]
  exact congrFun ((hx.2 ⟨q,hq,rfl⟩ ⟨r,hr,rfl⟩ h).trans he.symm)

variable [Fintype α] [Fintype δ]

/-- First part of the paper's valuated proximity theorem. -/
theorem valuated_vertex {F : Finset (Finset α)} {cost : Finset α → ℝ}
    (val : Valued F cost) (w : α → δ → ℤ) (b : δ → ℝ) (s : δ → ℤ)
    (Δ : ℕ) (hΔ : 0 < Δ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (reach : ∃ C ∈ F, ∀ a, (∑ e ∈ C, w e a) = s a)
    (x : α → ℝ) (hx : x ∈ (optimalMarginals F cost w b).extremePoints ℝ) :
    ∃ B ∈ F, (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C ∈ F, (∀ a, (∑ e ∈ C, w e a) = s a) → cost B ≤ cost C) ∧
      (∑ e, |x e - (if e ∈ B then 1 else 0)|) ≤
        (↑(P (Fintype.card δ) Δ + 2 * L (Fintype.card δ) Δ * D b s Δ) : ℝ) := by
  obtain ⟨p,h,eq⟩ := marginal_vertex hx
  obtain ⟨B,hb,good,best,d⟩ := EF.LP.proximity val h Δ (D b s Δ)
    bd s reach (ceil_gap b s Δ hΔ)
  rw [eq, radius_eq] at d
  exact ⟨B,hb,good,best,d⟩

/-- Second part: any specified integer optimizer at a first target. -/
theorem valuated_sensitivity {F : Finset (Finset α)} {cost : Finset α → ℝ}
    (val : Valued F cost) (w : α → δ → ℤ) (s t : δ → ℤ)
    (Δ : ℕ) (hΔ : 0 < Δ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (reach : ∃ C ∈ F, ∀ a, (∑ e ∈ C, w e a) = t a)
    (A : Finset α) (ha : A ∈ F) (eq : ∀ a, (∑ e ∈ A, w e a) = s a)
    (best : ∀ C ∈ F, (∀ a, (∑ e ∈ C, w e a) = s a) → cost A ≤ cost C) :
    ∃ B ∈ F, (∀ a, (∑ e ∈ B, w e a) = t a) ∧
      (∀ C ∈ F, (∀ a, (∑ e ∈ C, w e a) = t a) → cost B ≤ cost C) ∧
      (∑ e, |(if e ∈ A then (1 : ℝ) else 0) - (if e ∈ B then 1 else 0)|) ≤
        (↑(2 * P (Fintype.card δ) Δ + 2 * L (Fintype.card δ) Δ *
          D (fun i => (s i : ℝ)) t Δ) : ℝ) := by
  let b := fun i => (s i : ℝ)
  have gap (a : δ) : |s a - t a| ≤ (D b t Δ : ℤ) * (2 * (Δ : ℤ)) := by
    have h : |(s a : ℝ) - (t a : ℝ)| ≤ (D b t Δ : ℝ) * (2 * (Δ : ℝ)) :=
      ceil_gap b t Δ hΔ a
    exact_mod_cast h
  obtain ⟨B,hb,good,low,d⟩ := EF.LP.sensitivity val Δ (D b t Δ) bd ha s t eq best reach gap
  rw [radius_eq, radius_eq, mul_zero, add_zero, ← Nat.cast_add, ← add_assoc, ← two_mul] at d
  exact ⟨B,hb,good,low,d⟩

end X09
