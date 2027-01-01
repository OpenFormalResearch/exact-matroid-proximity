module
public import EF.LPProximity

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v}
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

/-- Explicit convex-combination definition of the basis polytope,
intersected with the real affine space of the weight equations. -/
def Slice (M : Matroid α) (w : α → δ → ℤ) (b : δ → ℝ) (x : α → ℝ) : Prop :=
  (∃ q : ↥(bases M) → ℝ, Prob q ∧ marginal q = x) ∧
  ∀ a, (∑ e, x e * (w e a : ℝ)) = b a

theorem linear_expectation (c : α → ℝ) (p : ↥𝓑 → ℝ) :
    (∑ e, marginal p e * c e) = avg p (obj 𝓑 (fun C => ∑ e ∈ C, c e)) := by
  have hi (C : Finset α) : (∑ e ∈ C, c e) = ∑ e, inc C e * c e := by
    simp [inc,ite_mul]
  simp only [marginal,avg,obj,hi,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem in_slice {M : Matroid α} {p : ↥(bases M) → ℝ}
    (h : Feas (col (bases M) w) b p) : Slice M w b (marginal p) :=
  ⟨⟨p,h.1,rfl⟩,Distance.moment h⟩

theorem Slice.lift {M : Matroid α} {x : α → ℝ} (hx : Slice M w b x)
    (c : α → ℝ)
    (opt : ∀ y, Slice M w b y → (∑ e, x e * c e) ≤ ∑ e, y e * c e)
    (ext : ∀ y z, Slice M w b y → Slice M w b z →
      (∀ e, y e + z e = 2 * x e) → ∀ e, y e = x e) :
    ∃ p : ↥(bases M) → ℝ, marginal p = x ∧ Vertex (fun C => ∑ e ∈ C, c e) w b p := by
  obtain ⟨⟨q,prob,rfl⟩,met⟩ := hx
  refine ⟨q,rfl,⟨⟨prob,?_⟩,?_⟩,?_⟩
  · intro a
    rw [← met a]
    simp only [marginal,avg,col,Distance.weight,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  · intro r hr
    simpa only [linear_expectation] using opt _ (in_slice hr)
  · intro r s hr hs mid
    exact ext _ _ (in_slice hr.1) (in_slice hs.1) mid

variable [Fintype δ]

/-- Strong proximity for exact integer weights with arbitrary real linear
costs, at a specified optimal vertex of the LP slice. No integrality or
genericity of the cost vector is required. -/
theorem exact_optimization (M : Matroid α) (w : α → δ → ℤ) (c : α → ℝ)
    (s : δ → ℤ) (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (reach : ∃ C : Finset α, M.IsBase ↑C ∧ ∀ a, (∑ e ∈ C, w e a) = s a)
    (x : α → ℝ) (hx : Slice M w (fun a => (s a : ℝ)) x)
    (opt : ∀ y, Slice M w (fun a => (s a : ℝ)) y →
      (∑ e, x e * c e) ≤ ∑ e, y e * c e)
    (ext : ∀ y z, Slice M w (fun a => (s a : ℝ)) y →
      Slice M w (fun a => (s a : ℝ)) z →
      (∀ e, y e + z e = 2 * x e) → ∀ e, y e = x e) :
    ∃ B : Finset α, M.IsBase ↑B ∧ (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C : Finset α, M.IsBase ↑C → (∀ a, (∑ e ∈ C, w e a) = s a) →
        (∑ e ∈ B, c e) ≤ ∑ e ∈ C, c e) ∧
      (∑ e, |x e - inc B e|) ≤ (radius (Fintype.card δ) Δ 0 : ℝ) := by
  obtain ⟨p,eq,h⟩ := hx.lift c opt ext
  obtain ⟨R,hr,hit⟩ := reach
  obtain ⟨B,hb,good,best,d⟩ := proximity (modular_valued M c) h Δ 0 bd s
    ⟨R,mem_bases.mpr hr,hit⟩ (fun _ => by simp)
  rw [eq] at d
  exact ⟨B,mem_bases.mp hb,good,fun C hc => best C (mem_bases.mpr hc),d⟩

end EF.LP
