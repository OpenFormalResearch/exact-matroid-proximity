module
public import FC9Basic
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section
noncomputable section
namespace X09
open Finset EF.Measure
open scoped Classical
universe u v
variable {ι : Type u} {τ : Type v} [Fintype τ]

/-- A positive atom of a nonnegative balanced row belongs to the same
face as the prescribed barycenter. Split off half of its mass, so the
remaining row can be normalized even for a single atom. -/
theorem grid_atom_in_face {S E : Set (ι → ℝ)} (h : IsExtreme ℝ (convexHull ℝ S) E)
    {q : ι → ℝ} (hq : q ∈ E) {z : τ → ι → ℝ} (hz : ∀ j, z j ∈ S)
    (r : τ → ℝ) (nn : ∀ j, 0 ≤ r j)
    (bal : ∀ k, avg r (fun j => z j k - q k) = 0)
    {i : τ} (hi : 0 < r i) : z i ∈ E := by
  let R := ∑ j, r j
  let c := r i / 2
  have bound : r i ≤ R := single_le_sum (fun j _ => nn j) (mem_univ i)
  have pos : 0 < R := hi.trans_le bound
  have cp : 0 < c := half_pos hi
  have dp : 0 < R - c := sub_pos.mpr ((half_lt_self hi).trans_le bound)
  let p := fun j => (r j - if j = i then c else 0) / (R-c)
  have scale (j) : (R-c) * p j = r j - if j = i then c else 0 :=
    mul_div_cancel₀ _ dp.ne'
  have pn (j) : 0 ≤ p j := by
    refine div_nonneg (sub_nonneg.mpr ?_) dp.le
    by_cases e : j = i
    · rw [ite_eq_left e,e]
      exact (half_lt_self hi).le
    rw [ite_eq_right e]
    exact nn j
  have mass : ∑ j, p j = 1 := by
    apply mul_left_cancel₀ dp.ne'
    simp only [mul_sum,scale,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,mul_one,R]
  let y := ∑ j, p j • z j
  have hy : y ∈ convexHull ℝ S := mem_convexHull_of_exists_fintype p z pn mass hz rfl
  have mix (k) : (R-c) * y k = R * q k - c * z i k := by
    have hh := bal k
    rw [EF.LP.Dual.centered r (fun j => z j k),sub_eq_zero] at hh
    unfold y
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,mul_sum,← mul_assoc,scale]
    simp only [sub_mul,
      ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
    rw [← avg,hh]
  apply h.left_mem_of_mem_openSegment (subset_convexHull ℝ _ (hz i)) hy hq
  refine ⟨c/R,(R-c)/R,div_pos cp pos,div_pos dp pos,?_,?_⟩
  · rw [← add_div,add_sub_cancel,div_self pos.ne']
  funext k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  rw [← add_div,mix,add_sub_cancel, mul_div_cancel_left₀ _ pos.ne']

variable [Fintype ι]

/-- Dot product in count coordinates. -/
def gridPrice (t z : ι → ℝ) : ℝ := ∑ k, t k * z k

/-- A price constant at both specified endpoints and strictly larger
at all atoms outside their face. No exposure assumption is needed. -/
theorem grid_face_price {S E : Set (ι → ℝ)} (h : IsExtreme ℝ (convexHull ℝ S) E)
    (ce : Convex ℝ E) {x y : ι → ℝ} (hx : x ∈ E) (hy : y ∈ E)
    {z : τ → ι → ℝ} (hz : ∀ j, z j ∈ S) (xi : ∃ i, z i = x) (yi : ∃ i, z i = y) :
    ∃ t, gridPrice t x = gridPrice t y ∧ ∀ j, gridPrice t (z j) ≤ gridPrice t x → z j ∈ E := by
  let q := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have hq : q ∈ E := ce hx hy (by norm_num) (by norm_num) (by norm_num)
  let g := fun j => if z j ∈ E then (0 : ℝ) else -1
  let u := fun k j => z j k - q k
  have test (r : τ → ℝ) (nn : ∀ j, 0 ≤ r j) (bal : ∀ k, avg r (u k) = 0) :
      0 ≤ avg r g := by
    refine sum_nonneg fun j _ => ?_
    rcases (nn j).eq_or_lt with e|p
    · rw [← e,zero_mul]
    rw [show g j = 0 from ite_eq_left (grid_atom_in_face h hq hz r nn bal p),mul_zero]
  obtain ⟨t,sep⟩ := EF.LP.Dual.farkas g u test
  have tilt (j) : 0 ≤ g j + (gridPrice t (z j) - gridPrice t q) := by
    simpa only [u,mul_sub,sum_sub_distrib,gridPrice] using sep j
  obtain ⟨i,ei⟩ := xi
  obtain ⟨j,ej⟩ := yi
  have low := tilt i
  have high := tilt j
  simp only [g,ei,ej,hx,hy,ite_true] at low high
  have midpoint : gridPrice t q = 1/2 * gridPrice t x + 1/2 * gridPrice t y := by
    rw [gridPrice,gridPrice,gridPrice,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [q,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨t,by linarith only [low,high,midpoint],?_⟩
  intro l cheap
  by_contra bad
  have bound := tilt l
  rw [show g l = -1 from ite_eq_right bad] at bound
  linarith only [low,high,midpoint,bound,cheap]

end X09
end
