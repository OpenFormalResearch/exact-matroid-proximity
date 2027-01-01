module
public import FC9Primitive

@[expose] public section
noncomputable section
namespace X09
open Finset EF.Grid
universe u v
variable {ι : Type u} [Fintype ι] {δ : Type v}
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ} {s : δ → ℤ}
variable {a b : ι → ℝ} {d x y : ι → ℤ}

/-- Along a primitive direction, any nonzero lattice displacement has
at least the length of one primitive step. -/
theorem grid_primitive_le (prim : univ.gcd d = 1) (ne : x ≠ y) {r : ℝ}
    (eq : gridReal y - gridReal x = r • gridReal d) :
    (∑ i, |(d i : ℝ)|) ≤ EF.Grid.dist x y := by
  obtain ⟨k,rfl⟩ := grid_integral_scale prim eq
  have nk : k ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,zero_smul,sub_eq_zero] at eq
    exact ne (gridReal_injective eq.symm)
  have one : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs nk
  calc
    _ ≤ |(k : ℝ)| * ∑ i, |(d i : ℝ)| :=
      le_mul_of_one_le_left (sum_nonneg fun _ _ => abs_nonneg _) one
    _ = _ := by
      rw [mul_sum,EF.Grid.dist]
      refine sum_congr rfl fun i _ => ?_
      rw [← abs_mul,abs_sub_comm (x i : ℝ)]
      exact congrArg abs (congrFun eq i).symm

variable [DecidableEq ι]

/-- Consecutiveness in the optimal set is equivalent to primitivity
of the displacement. The assertion holds even off the edges. -/
theorem grid_gap_iff_primitive (m : MConvex X c)
    (hx : x ∈ gridOpt X c w s) (hy : y ∈ gridOpt X c w s) (ne : x ≠ y) :
    (∀ z ∈ gridOpt X c w s, gridReal z ∉ openSegment ℝ (gridReal x) (gridReal y)) ↔
      univ.gcd (y - x) = 1 := by
  constructor
  · intro gap
    obtain ⟨pos,d,_,eq⟩ := grid_factor (sub_ne_zero.mpr ne.symm)
    let k := univ.gcd (y-x)
    change 0 < k at pos
    change k = 1
    by_contra bad
    have lt : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have kp : (0 : ℝ) < k := zero_lt_one.trans lt
    have seg : gridReal (x+d) ∈ openSegment ℝ (gridReal x) (gridReal y) := by
      rw [openSegment_eq_image']
      refine ⟨1/(k : ℝ),⟨div_pos zero_lt_one kp,(div_lt_one kp).mpr lt⟩,?_⟩
      funext i
      have hh : (y i : ℝ) - x i = (k : ℝ) * (d i : ℝ) := by
        rw [← Int.cast_sub,← Int.cast_mul]
        exact congrArg (Int.cast (R := ℝ)) (eq i)
      simp only [gridReal,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Int.cast_add]
      rw [hh,← mul_assoc,div_mul_cancel₀ _ kp.ne',one_mul]
    have hull : gridReal (x+d) ∈ gridHull X c w s :=
      (convex_convexHull ℝ _).openSegment_subset (gridOpt_mem_hull hx) (gridOpt_mem_hull hy) seg
    exact gap (x+d) (grid_saturated m hull) seg
  intro prim z _ seg
  rw [openSegment_eq_image'] at seg
  obtain ⟨t,⟨lo,hi⟩,e⟩ := seg
  have diff : gridReal z - gridReal x = t • gridReal (y - x) := by
    have sub : gridReal (y - x) = gridReal y - gridReal x := by
      funext i
      exact Int.cast_sub _ _
    dsimp only at e
    rw [← e,add_sub_cancel_left,sub]
  obtain ⟨k,rfl⟩ := grid_integral_scale prim diff
  have kp : 0 < k := by exact_mod_cast lo
  have ks : k < 1 := by exact_mod_cast hi
  omega

variable [Fintype δ]

/-- Corollary 9, last assertion. This version quantifies over every
primitive direction parallel to the edge, in either orientation. -/
theorem grid_primitive_direction (m : MConvex X c) (fin : X.Finite) (Δ : ℕ)
    (bd : ∀ e j, |w e j| ≤ (Δ : ℤ))
    (face : IsExtreme ℝ (gridHull X c w s) (segment ℝ a b)) (ne : a ≠ b)
    (prim : univ.gcd d = 1) (dir : ∃ r : ℝ, b - a = r • gridReal d) :
    (∑ i, |(d i : ℝ)|) ≤ (↑(2 * P (Fintype.card δ) Δ) : ℝ) := by
  obtain ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩ := grid_edge_endpoints face ne
  have xy : x ≠ y := fun e => ne (congrArg gridReal e)
  obtain ⟨z,_,az,xz,_,size⟩ := grid_face_step m fin Δ bd face (convex_segment _ _)
    hx hy (left_mem_segment _ _ _) (right_mem_segment _ _ _) xy
  obtain ⟨t,eq⟩ := grid_line (left_mem_segment _ _ _) (right_mem_segment _ _ _) az ne
  obtain ⟨r,er⟩ := dir
  rw [er,smul_smul] at eq
  exact (grid_primitive_le prim xz eq).trans size

/-- The primitive direction with positive integer edge multiplier,
its gcd normalization, and its bound are obtained simultaneously. -/
theorem grid_primitive (m : MConvex X c) (fin : X.Finite) (Δ : ℕ)
    (bd : ∀ e j, |w e j| ≤ (Δ : ℤ))
    (face : IsExtreme ℝ (gridHull X c w s) (segment ℝ a b)) (ne : a ≠ b) :
    ∃ (d : ι → ℤ) (k : ℤ), univ.gcd d = 1 ∧ 0 < k ∧ b - a = (k : ℝ) • gridReal d ∧
      (∑ i, |(d i : ℝ)|) ≤ (↑(2 * P (Fintype.card δ) Δ) : ℝ) := by
  obtain ⟨d,k,prim,pos,eq⟩ := grid_primitive_exists face ne
  exact ⟨d,k,prim,pos,eq,grid_primitive_direction m fin Δ bd face ne prim ⟨_,eq⟩⟩

end X09
end
