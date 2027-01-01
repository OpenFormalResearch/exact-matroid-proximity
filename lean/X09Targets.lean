module
public import EF.LPLinear
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace X09
open EF EF.LP Finset
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]

/-- Pi uses the maximum norm. The argument of the natural ceiling is nonnegative. -/
def D (b : δ → ℝ) (s : δ → ℤ) (Δ : ℕ) : ℕ :=
  ⌈‖b - (fun a => (s a : ℝ))‖ / (2 * (Δ : ℝ))⌉₊

def L (m Δ : ℕ) : ℕ := (4*m*Δ + 1)^m
def T (m Δ : ℕ) : ℕ := (2*Δ + 1)^m
def P (m Δ : ℕ) : ℕ := 2*m + 2*L m Δ * ((T m Δ)^2 + m)

theorem ceil_gap (b : δ → ℝ) (s : δ → ℤ) (Δ : ℕ) (hΔ : 0 < Δ) (a : δ) :
    |b a - (s a : ℝ)| ≤ (D b s Δ : ℝ) * (2 * (Δ : ℝ)) := by
  have pos : (0 : ℝ) < 2 * (Δ : ℝ) :=
    mul_pos (by norm_num) (by exact_mod_cast hΔ)
  have h := norm_le_pi_norm (b - (fun i => (s i : ℝ))) a
  rw [Pi.sub_apply, Real.norm_eq_abs] at h
  exact h.trans ((div_le_iff₀ pos).mp (Nat.le_ceil _))

theorem radius_eq (m Δ d : ℕ) :
    EF.LP.radius m Δ d = P m Δ + 2 * L m Δ * d := by
  unfold EF.LP.radius P T L
  rw [← add_assoc (((2*Δ+1)^m)^2) m d, mul_add _ _ d, mul_add 2,
    ← mul_assoc 2, ← mul_assoc 2, ← add_assoc]

/-- Specified LP vertex at real b; an optimal basis at any reachable integer s.
No assumed uniqueness, perturbation, or bound on the real cost. -/
theorem targets (M : Matroid α) (w : α → δ → ℤ) (c : α → ℝ)
    (b : δ → ℝ) (s : δ → ℤ) (Δ : ℕ) (hΔ : 0 < Δ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (reach : ∃ C : Finset α, M.IsBase ↑C ∧ ∀ a, (∑ e ∈ C, w e a) = s a)
    (x : α → ℝ) (hx : Slice M w b x)
    (opt : ∀ y, Slice M w b y → (∑ e, x e * c e) ≤ ∑ e, y e * c e)
    (ext : ∀ y z, Slice M w b y → Slice M w b z →
      (∀ e, y e + z e = 2 * x e) → ∀ e, y e = x e) :
    ∃ B : Finset α, M.IsBase ↑B ∧ (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C : Finset α, M.IsBase ↑C → (∀ a, (∑ e ∈ C, w e a) = s a) →
        (∑ e ∈ B, c e) ≤ ∑ e ∈ C, c e) ∧
      (∑ e, |x e - inc B e|) ≤
        (↑(P (Fintype.card δ) Δ + 2 * L (Fintype.card δ) Δ * D b s Δ) : ℝ) := by
  obtain ⟨p,eq,h⟩ := hx.lift c opt ext
  obtain ⟨R,hr,hit⟩ := reach
  obtain ⟨B,hb,good,best,d⟩ := EF.LP.proximity (modular_valued M c) h Δ (D b s Δ)
    bd s ⟨R,mem_bases.mpr hr,hit⟩ (ceil_gap b s Δ hΔ)
  rw [eq, radius_eq] at d
  exact ⟨B,mem_bases.mp hb,good,fun C hc => best C (mem_bases.mpr hc),d⟩

end X09
