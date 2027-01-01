module
public import EF.LPSensitivity

/-! Convex interpolation on the face of optimal distributions.
The extra statistic can be any real-valued function on the family. -/
@[expose] public section
noncomputable section
namespace EF.LP.Center
open Finset EF.Measure
universe u v
variable {τ : Type u} {δ : Type v}

def mix (q r : τ → ℝ) (t : ℝ) : τ → ℝ := fun i ↦ (1-t) * q i + t * r i

variable [Fintype τ] {q r : τ → ℝ} {t : ℝ}
  {V : τ → δ → ℝ} {c : τ → ℝ} {b : δ → ℝ}

theorem average (q r : τ → ℝ) (t : ℝ) (g : τ → ℝ) :
    avg (mix q r t) g = (1-t) * avg q g + t * avg r g := by
  unfold avg mix
  simp_rw [add_mul,mul_assoc]
  rw [sum_add_distrib,← mul_sum,← mul_sum]

theorem optimal (hq : Optimal V c b q) (hr : Optimal V c b r) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Optimal V c b (mix q r t) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (hq.1.1.1 i))
      (mul_nonneg lo (hr.1.1.1 i))
  · unfold mix
    rw [sum_add_distrib,← mul_sum,← mul_sum,hq.1.1.2,hr.1.1.2]
    ring
  · intro a
    rw [average,hq.1.2 a,hr.1.2 a]
    ring
  intro y hy
  have eq : avg r c = avg q c := le_antisymm (hr.2 q hq.1) (hq.2 r hr.1)
  rw [average,eq]
  exact le_trans (le_of_eq (by ring : (1-t) * avg q c + t * avg q c = avg q c)) (hq.2 y hy)

theorem between (hq : Optimal V c b q) (hr : Optimal V c b r)
    (g : τ → ℝ) (P : ℝ) (lo : avg q g ≤ P) (hi : P ≤ avg r g) :
    ∃ p, Optimal V c b p ∧ avg p g = P := by
  rcases lo.eq_or_lt with eq|lt
  · exact ⟨q,hq,eq⟩
  have den : 0 < avg r g - avg q g := sub_pos.mpr (lt.trans_le hi)
  let t := (P - avg q g) / (avg r g - avg q g)
  have tl : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) den.le
  have tu : t ≤ 1 := (div_le_one den).mpr (sub_le_sub hi le_rfl)
  refine ⟨mix q r t,optimal hq hr tl tu,?_⟩
  rw [average]
  calc
    _ = t * (avg r g - avg q g) + avg q g := by ring
    _ = P := by unfold t; rw [div_mul_cancel₀ _ den.ne',sub_add_cancel]

end EF.LP.Center
end
