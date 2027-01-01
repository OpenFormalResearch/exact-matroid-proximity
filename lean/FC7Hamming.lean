module
public import FC7Edge

/-!
The index set of different coordinates gives the Hamming length.
The zero valuation yields the integer hull of a Mathlib matroid.
-/

@[expose] public section
noncomputable section
namespace FC7
open Finset EF EF.LP
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
    {F : Finset (Finset α)} {c : Finset α → ℝ}

theorem indicator_hamming (A B : Finset α) :
    (∑ e, |inc A e - inc B e|) =
      ((univ.filter fun e => inc A e ≠ inc B e).card : ℝ) := by
  have each (e) : |inc A e - inc B e| = if inc A e ≠ inc B e then 1 else 0 := by
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> norm_num [inc,ha,hb]
  simp only [each,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- Corollary 7, with the Hamming length counted as a natural number. -/
theorem edge_hamming (v : Valued F c) (w : α → δ → ℤ) (b : δ → ℝ)
    (pos : 1 ≤ Fintype.card δ) (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (x y : α → ℝ) (h : IsExtreme ℝ (optimalHull F c w b) (segment ℝ x y)) :
    (univ.filter fun e => x e ≠ y e).card ≤ 2 * X09.P (Fintype.card δ) Δ := by
  obtain ⟨⟨A,_,rfl⟩,⟨B,_,rfl⟩⟩ := ends_mem h
  have dist := edge_length v w b pos Δ bd _ _ h
  rw [indicator_hamming] at dist
  exact_mod_cast dist

omit [Fintype α] [DecidableEq α] in
/-- The maximizers of a real linear functional form an extreme set. -/
theorem argmax_extreme (K : Set (α → ℝ)) (l : (α → ℝ) →ₗ[ℝ] ℝ) :
    IsExtreme ℝ K {z ∈ K | ∀ u ∈ K, l u ≤ l z} := by
  refine ⟨fun _ h => h.1,?_⟩
  intro x hx y hy z hz seg
  obtain ⟨a,b,pa,pb,sum,eq⟩ := seg
  have mid := congrArg l eq
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at mid
  have hi : l z ≤ l x := by
    apply le_of_mul_le_mul_left _ pa
    have bound := mul_le_mul_of_nonneg_left (hz.2 y hy) pb.le
    have norm := congrArg (fun t => t * l z) sum
    change (a+b) * l z = 1 * l z at norm
    linarith only [bound,norm,mid]
  exact ⟨hx,fun u hu => (hz.2 u hu).trans hi⟩

/-- Direct exposed-segment version. No certificate of integral endpoints
or uniqueness of any optimum is required. -/
theorem exposed_edge_hamming (v : Valued F c) (w : α → δ → ℤ) (b : δ → ℝ)
    (pos : 1 ≤ Fintype.card δ) (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (x y : α → ℝ)
    (h : ∃ l : (α → ℝ) →ₗ[ℝ] ℝ, segment ℝ x y =
      {z ∈ optimalHull F c w b | ∀ u ∈ optimalHull F c w b, l u ≤ l z}) :
    (univ.filter fun e => x e ≠ y e).card ≤ 2 * X09.P (Fintype.card δ) Δ := by
  obtain ⟨l,eq⟩ := h
  apply edge_hamming v w b pos Δ bd x y
  rw [eq]
  exact argmax_extreme _ l

/-- The zero-cost specialization, stated without any objective or
optimality predicate. The hull consists of all feasible basis indicators. -/
theorem integer_hull_hamming (M : Matroid α) (w : α → δ → ℤ) (b : δ → ℝ)
    (pos : 1 ≤ Fintype.card δ) (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (x y : α → ℝ) (h : IsExtreme ℝ
      (convexHull ℝ {z : α → ℝ | ∃ A : Finset α, M.IsBase ↑A ∧
        (∀ a, (∑ e ∈ A, (w e a : ℝ)) = b a) ∧
        (fun e => if e ∈ A then (1 : ℝ) else 0) = z}) (segment ℝ x y)) :
    (univ.filter fun e => x e ≠ y e).card ≤ 2 * X09.P (Fintype.card δ) Δ := by
  have val : Valued (bases M) (fun _ => (0 : ℝ)) := by
    simpa using modular_valued M (fun _ => (0 : ℝ))
  apply edge_hamming val w b pos Δ bd x y
  simpa only [optimalHull,Best,mem_bases,wt,funext_iff,inc,le_refl,implies_true,
    and_true,and_assoc] using h

end FC7
end
