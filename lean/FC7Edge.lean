module
public import FC7Perturb

/-!
Corollary 7. The input is an extreme segment of the actual convex
hull of optimal indicators. Its endpoints, a price selecting the
segment, and the exact minimizers after perturbation are derived.
-/

@[expose] public section
noncomputable section
namespace FC7
open Finset EF EF.LP
universe u v
variable {α : Type u} {δ : Type v}

/-- An exact integer minimizer with real right hand side. -/
def Best (F : Finset (Finset α)) (c : Finset α → ℝ) (w : α → δ → ℤ)
    (b : δ → ℝ) (A : Finset α) : Prop :=
  A ∈ F ∧ wt w A = b ∧ ∀ C ∈ F, wt w C = b → c A ≤ c C

variable [DecidableEq α]

/-- Convex hull of exact optimal indicators, not of LP marginals. -/
def optimalHull (F : Finset (Finset α)) (c : Finset α → ℝ)
    (w : α → δ → ℤ) (b : δ → ℝ) : Set (α → ℝ) :=
  convexHull ℝ {x | ∃ A, Best F c w b A ∧ inc A = x}

variable [Fintype α] {F : Finset (Finset α)} {c : Finset α → ℝ}
  {w : α → δ → ℤ} {b : δ → ℝ} {A B : Finset α}

/-- The two-only property is proved for a new valuation. The input
valuation may have arbitrarily many exact optima. -/
theorem select_pair (v : Valued F c) (ha : Best F c w b A) (hb : Best F c w b B)
    (h : IsExtreme ℝ (optimalHull F c w b) (segment ℝ (inc A) (inc B))) :
    ∃ f : Finset α → ℝ, Valued F f ∧ f A = f B ∧
      ∀ C ∈ F, wt w C = b → C ≠ A → C ≠ B → f A < f C := by
  classical
  let I := {U : Finset α // Best F c w b U}
  let z := fun i : I => inc i.val
  obtain ⟨t,tie,strict⟩ := expose (S := {x | ∃ U, Best F c w b U ∧ inc U = x})
    z (fun i => ⟨i.val,i.property,rfl⟩)
    ⟨⟨A,ha⟩,rfl⟩ ⟨⟨B,hb⟩,rfl⟩ h
  rw [indicator_price,indicator_price] at tie
  have eq := le_antisymm (ha.2.2 B hb.1 hb.2.1) (hb.2.2 A ha.1 ha.2.1)
  obtain ⟨ε,pos,val,keep⟩ := perturb v ha.1 t
  refine ⟨_,val,by rw [eq,tie],?_⟩
  intro C hc ec na nb
  rcases (ha.2.2 C hc ec).eq_or_lt with tieC|gt
  · have win : Best F c w b C :=
      ⟨hc,ec,fun D hd ed => tieC.symm.trans_le (ha.2.2 D hd ed)⟩
    have out : inc C ∉ segment ℝ (inc A) (inc B) :=
      fun seg => (binary_segment seg).elim na nb
    have lt : (∑ e, t e * inc A e) < ∑ e, t e * inc C e := strict ⟨C,win⟩ out
    rw [indicator_price,indicator_price] at lt
    rw [tieC]
    exact add_lt_add_right (mul_lt_mul_of_pos_left lt pos) _
  exact keep C hc gt

omit [Fintype α] in
/-- Every endpoint is a generating optimal indicator. -/
theorem ends_mem {x y : α → ℝ}
    (h : IsExtreme ℝ (optimalHull F c w b) (segment ℝ x y)) :
    (∃ A, Best F c w b A ∧ inc A = x) ∧ (∃ B, Best F c w b B ∧ inc B = y) := by
  have hx := h.extremePoints_subset_extremePoints (endpoint x y)
  have hy := h.extremePoints_subset_extremePoints (show y ∈ (segment ℝ x y).extremePoints ℝ by
    rw [segment_symm]; exact endpoint y x)
  unfold optimalHull at hx hy
  exact ⟨extremePoints_convexHull_subset hx,extremePoints_convexHull_subset hy⟩

variable [Fintype δ]

/-- The integral value of the target follows from either endpoint.
An extreme segment may be degenerate. -/
theorem edge_length (v : Valued F c) (w : α → δ → ℤ) (b : δ → ℝ)
    (pos : 1 ≤ Fintype.card δ) (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (x y : α → ℝ) (h : IsExtreme ℝ (optimalHull F c w b) (segment ℝ x y)) :
    (∑ e, |x e - y e|) ≤ 2 * (X09.P (Fintype.card δ) Δ : ℝ) := by
  obtain ⟨⟨A,ha,rfl⟩,⟨B,hb,rfl⟩⟩ := ends_mem h
  obtain ⟨f,vf,tie,strict⟩ := select_pair v ha hb h
  let s := fun a => ∑ e ∈ A, w e a
  have hit (C : Finset α) : wt w C = b ↔ ∀ a, (∑ e ∈ C, w e a) = s a := by
    rw [← ha.2.1,funext_iff]
    simp only [weight_eq,s,Int.cast_inj]
  have ea := (hit A).mp ha.2.1
  have eb := (hit B).mp hb.2.1
  have low (C) (hc : C ∈ F) (ec : ∀ a, (∑ e ∈ C, w e a) = s a) : f A ≤ f C := by
    by_cases na : C = A
    · rw [na]
    by_cases nb : C = B
    · rw [nb,tie]
    exact (strict C hc ((hit C).mpr ec) na nb).le
  have dist := exposed_pair vf ha.1 hb.1 pos Δ bd ea eb low
    (fun C hc ec => tie.symm.trans_le (low C hc ec)) (by
      intro C hc ec opt
      by_contra! n
      exact (strict C hc ((hit C).mpr ec) n.1 n.2).not_ge (opt A ha.1 ea))
  rwa [X09.radius_eq,mul_zero,add_zero] at dist

end FC7
end
