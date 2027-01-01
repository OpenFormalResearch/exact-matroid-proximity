module
public import EF.LPExist
public import EF.LPTie
public import EF.LPLinear

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

omit [Fintype α] [Fintype δ] [DecidableEq α] in
theorem atom_feasible {A : Finset α} (ha : A ∈ 𝓑)
    {s : δ → ℤ} (eq : ∀ a, (∑ e ∈ A, w e a) = s a) :
    ∃ q, Feas (col 𝓑 w) (fun a => (s a : ℝ)) q := by
  classical
  let q : ↥𝓑 → ℝ := fun i => if i = ⟨A,ha⟩ then 1 else 0
  refine ⟨q,⟨fun i => ?_,?_⟩,?_⟩
  · unfold q; split <;> simp
  · simp [q]
  · intro a
    simp [avg,q,ite_mul,col,weight_eq]
    exact_mod_cast eq a

/-- Stability at integral optima, for arbitrary choices of an optimum
at the first target. The bound is the sum of two LP radii. -/
theorem sensitivity (val : Valued 𝓑 c) (Δ d : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    {A : Finset α} (ha : A ∈ 𝓑) (s t : δ → ℤ)
    (eq : ∀ a, (∑ e ∈ A, w e a) = s a)
    (best : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c A ≤ c C)
    (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, w e a) = t a)
    (gap : ∀ a, |s a - t a| ≤ (d : ℤ) * (2 * (Δ : ℤ))) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, w e a) = t a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = t a) → c B ≤ c C) ∧
      (∑ e, |inc A e - inc B e|) ≤
        (radius (Fintype.card δ) Δ 0 : ℝ) + (radius (Fintype.card δ) Δ d : ℝ) := by
  obtain ⟨c',v,ordered,strict⟩ := break_tie val ha
  obtain ⟨q,hq⟩ := atom_feasible ha eq
  obtain ⟨p,hp⟩ := exists_vertex hq c'
  obtain ⟨A',ha',eq',best',d₀⟩ :=
    proximity v hp Δ 0 bd s ⟨_,ha,eq⟩ (fun _ => by simp)
  have same : A' = A := strict _ ha' (best _ ha' eq') (best' _ ha eq)
  subst A'
  obtain ⟨B,hb,hit,low,d₁⟩ := proximity v hp Δ d bd t reach
    (fun a => by exact_mod_cast gap a)
  refine ⟨B,hb,hit,fun C hc h => ordered B hb C hc (low C hc h),?_⟩
  refine le_trans ?_ (add_le_add d₀ d₁)
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [abs_sub_comm (marginal p e) (inc A e)]
  exact abs_sub_le _ _ _

end EF.LP
