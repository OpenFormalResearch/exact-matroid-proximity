module
public import FC9Step
public import FC9Saturation

@[expose] public section
noncomputable section
namespace X09
open EF.Grid
universe u v
variable {ι : Type u} {δ : Type v}
variable {a b : ι → ℝ} {x y z : ι → ℤ}

theorem gridReal_injective : Function.Injective (gridReal (ι := ι)) := by
  intro x y h
  exact funext fun i => Int.cast_injective (α := ℝ) (congrFun h i)

/-- Three points on a segment are collinear even when the two used
for the line coordinates are not the endpoints of the original edge. -/
theorem grid_line {u v w : ι → ℝ} (hu : u ∈ segment ℝ a b) (hv : v ∈ segment ℝ a b)
    (hw : w ∈ segment ℝ a b) (ne : u ≠ v) :
    ∃ t : ℝ, w - u = t • (v-u) := by
  rw [segment_eq_image'] at hu hv hw
  obtain ⟨r,_,rfl⟩ := hu
  obtain ⟨s,_,rfl⟩ := hv
  obtain ⟨d,_,rfl⟩ := hw
  have diff : s - r ≠ 0 := sub_ne_zero.mpr (fun e => ne (by rw [e]))
  refine ⟨(d-r)/(s-r),?_⟩
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← sub_smul,← sub_smul,
    smul_smul,div_mul_cancel₀ _ diff]

/-- For collinear points, the coordinate box is exactly the interval. -/
theorem grid_segment_box (ax : gridReal x ∈ segment ℝ a b)
    (ay : gridReal y ∈ segment ℝ a b) (az : gridReal z ∈ segment ℝ a b) (ne : x ≠ y)
    (box : ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) :
    gridReal z ∈ segment ℝ (gridReal x) (gridReal y) := by
  obtain ⟨t,eq⟩ := grid_line ax ay az (gridReal_injective.ne ne)
  rw [segment_eq_image']
  refine ⟨t,?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have h := congrFun eq i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,gridReal] at h
    have bnd := box i
    rcases lt_or_gt_of_ne hi with lt|gt
    · rw [min_eq_left lt.le,max_eq_right lt.le] at bnd
      have p : 0 < (y i : ℝ) - x i := sub_pos.mpr (Int.cast_lt.mpr lt)
      have l : (x i : ℝ) ≤ z i := Int.cast_le.mpr bnd.1
      have u : (z i : ℝ) ≤ y i := Int.cast_le.mpr bnd.2
      exact ⟨le_of_mul_le_mul_right (by linarith only [l,h]) p,
        le_of_mul_le_mul_right (by linarith only [u,h]) p⟩
    rw [min_eq_right gt.le,max_eq_left gt.le] at bnd
    have p : 0 < (x i : ℝ) - y i := sub_pos.mpr (Int.cast_lt.mpr gt)
    have l : (y i : ℝ) ≤ z i := Int.cast_le.mpr bnd.1
    have u : (z i : ℝ) ≤ x i := Int.cast_le.mpr bnd.2
    exact ⟨le_of_mul_le_mul_right (by linarith only [u,h]) p,
      le_of_mul_le_mul_right (by linarith only [l,h]) p⟩
  dsimp only
  rw [← eq,add_sub_cancel]

variable [Fintype ι] [DecidableEq ι] [Fintype δ]
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ} {s : δ → ℤ}

/-- Corollary 9, second assertion. The original edge endpoints are
arbitrary real vectors. The specified pair may lie anywhere on it. -/
theorem grid_consecutive (m : MConvex X c) (fin : X.Finite) (Δ : ℕ)
    (bd : ∀ e k, |w e k| ≤ (Δ : ℤ))
    (face : IsExtreme ℝ (gridHull X c w s) (segment ℝ a b))
    (ax : gridReal x ∈ segment ℝ a b) (ay : gridReal y ∈ segment ℝ a b) (ne : x ≠ y)
    (gap : ∀ z ∈ gridOpt X c w s, gridReal z ∉ openSegment ℝ (gridReal x) (gridReal y)) :
    (∑ i, |(x i : ℝ) - y i|) ≤ (↑(2 * P (Fintype.card δ) Δ) : ℝ) := by
  have hx := grid_saturated m (face.subset ax)
  have hy := grid_saturated m (face.subset ay)
  obtain ⟨z,hz,az,xz,box,size⟩ := grid_face_step m fin Δ bd face (convex_segment a b)
    hx hy ax ay ne
  have yz : y = z := by
    by_contra bad
    exact gap z hz (mem_openSegment_of_ne_left_right (gridReal_injective.ne xz)
      (gridReal_injective.ne bad) (grid_segment_box ax ay az ne box))
  exact yz.symm ▸ size

end X09
end
