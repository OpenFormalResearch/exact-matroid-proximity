module
public import FC9Gap
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section
noncomputable section
namespace X09
open Finset EF.Grid
universe u v
variable {ι : Type u} {δ : Type v} {a b : ι → ℝ}

/-- An endpoint of a nondegenerate segment is extreme in that segment. -/
theorem grid_left_extreme (ne : a ≠ b) : a ∈ (segment ℝ a b).extremePoints ℝ := by
  refine ⟨left_mem_segment _ _ _,?_⟩
  intro u hu v hv seg
  rw [segment_eq_image'] at hu hv
  obtain ⟨r,hr,rfl⟩ := hu
  obtain ⟨s,hs,rfl⟩ := hv
  obtain ⟨c,d,hc,hd,unit,eq⟩ := seg
  rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,unit,one_smul,
    ← add_smul,add_eq_left] at eq
  have zero := (smul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ne.symm)
  have rz : r = 0 := by
    by_contra bad
    exact (add_pos_of_pos_of_nonneg (mul_pos hc (lt_of_le_of_ne hr.1 (Ne.symm bad)))
      (mul_nonneg hd.le hs.1)).ne' zero
  simp only [rz,zero_smul,add_zero]

variable [Fintype ι]
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ} {s : δ → ℤ}
variable {d x y : ι → ℤ}

/-- Both endpoints really are optimal lattice points. -/
theorem grid_edge_endpoints (face : IsExtreme ℝ (gridHull X c w s) (segment ℝ a b))
    (ne : a ≠ b) :
    (∃ x ∈ gridOpt X c w s, gridReal x = a) ∧ (∃ y ∈ gridOpt X c w s, gridReal y = b) := by
  have right : b ∈ (segment ℝ a b).extremePoints ℝ := by
    rw [segment_symm]
    exact grid_left_extreme ne.symm
  exact ⟨extremePoints_convexHull_subset (face.extremePoints_subset_extremePoints
    (grid_left_extreme ne)),extremePoints_convexHull_subset
      (face.extremePoints_subset_extremePoints right)⟩

/-- Nonzero integral vectors have a primitive factor with positive multiplier. -/
theorem grid_factor {u : ι → ℤ} (ne : u ≠ 0) :
    0 < univ.gcd u ∧ ∃ d : ι → ℤ, univ.gcd d = 1 ∧ ∀ i, u i = univ.gcd u * d i := by
  have nz : univ.gcd u ≠ 0 :=
    fun e => ne (funext fun i => gcd_eq_zero_iff.mp e i (mem_univ i))
  have pos : 0 < univ.gcd u :=
    lt_of_le_of_ne (Int.nonneg_of_normalize_eq_self normalize_gcd) nz.symm
  choose d h using fun i => (gcd_dvd (f := u) (mem_univ i))
  refine ⟨pos,d,?_,h⟩
  apply mul_left_cancel₀ nz
  rw [mul_one]
  calc
    _ = univ.gcd (fun i => univ.gcd u * d i) := by rw [Finset.gcd_mul_left,Finset.normalize_gcd]
    _ = _ := by rw [← funext h]

/-- Bézout shows that real multiples of a primitive vector that stay
in the lattice have integral multiplier. -/
theorem grid_integral_scale (prim : univ.gcd d = 1) {r : ℝ}
    (eq : gridReal y - gridReal x = r • gridReal d) : ∃ k : ℤ, r = (k : ℝ) := by
  obtain ⟨g,hg⟩ := gcd_eq_sum_mul univ d
  have unit : (∑ i, (d i : ℝ) * (g i : ℝ)) = 1 := by
    exact_mod_cast hg.symm.trans prim
  refine ⟨∑ i, (y i - x i) * g i,?_⟩
  rw [Int.cast_sum]
  calc
    r = r * (∑ i, (d i : ℝ) * (g i : ℝ)) := by rw [unit,mul_one]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Int.cast_mul,Int.cast_sub,← mul_assoc]
      exact congrArg (fun z : ℝ => z * (g i : ℝ)) (congrFun eq i).symm

/-- The canonical primitive direction of an arbitrary nondegenerate
edge exists, without assuming integrality of its endpoints. -/
theorem grid_primitive_exists (face : IsExtreme ℝ (gridHull X c w s) (segment ℝ a b))
    (ne : a ≠ b) :
    ∃ (d : ι → ℤ) (k : ℤ), univ.gcd d = 1 ∧ 0 < k ∧ b - a = (k : ℝ) • gridReal d := by
  obtain ⟨⟨x,_,rfl⟩,⟨y,_,rfl⟩⟩ := grid_edge_endpoints face ne
  have xy : x ≠ y := fun e => ne (congrArg gridReal e)
  obtain ⟨pos,d,prim,eq⟩ := grid_factor (sub_ne_zero.mpr xy.symm)
  refine ⟨d,_,prim,pos,?_⟩
  funext i
  have hh := congrArg (Int.cast (R := ℝ)) (eq i)
  simpa only [gridReal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul] using hh

end X09
end
