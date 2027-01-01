module
public import FC9Basic
public import EF.GridSample
public import EF.Rounding

/-! Saturation of the exact-fibre minimizers in the original lattice.
The convex combination has arbitrary real coefficients. Only its finite
support is put into a box, so the domain itself may be unbounded. -/
@[expose] public section
noncomputable section
namespace X09
open Finset EF EF.Grid
universe u v
variable {ι : Type u} [Fintype ι] {δ : Type v}
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ} {s : δ → ℤ}
variable {β : Type} [Fintype β] {x : ι → ℤ}

/-- The same integral weight equations hold at an integral barycentre. -/
theorem grid_mean_weight (z : β → ι → ℤ) (p : β → ℝ) (unit : ∑ t, p t = 1)
    (hit : ∀ t, weight w (z t) = s)
    (avg : ∀ i, ∑ t, p t * (z t i : ℝ) = (x i : ℝ)) : weight w x = s := by
  funext a
  apply Int.cast_injective (α := ℝ)
  calc
    (weight w x a : ℝ) = ∑ t, p t * (weight w (z t) a : ℝ) := by
      simp only [weight,Int.cast_sum,Int.cast_mul,mul_sum]
      rw [sum_comm (s := (univ : Finset β))]
      simp only [← mul_assoc,← sum_mul,avg]
    _ = (s a : ℝ) := by simp only [hit,← sum_mul,unit,one_mul]

variable [DecidableEq ι]

/-- Real-weighted Jensen inequality at integral means, including membership.
The lower corner of the supporting box accounts for negative counts. -/
theorem grid_jensen (m : MConvex X c) (z : β → ι → ℤ) (mem : ∀ t, z t ∈ X)
    (p : β → ℝ) (nn : ∀ t, 0 ≤ p t) (unit : ∑ t, p t = 1)
    (avg : ∀ i, ∑ t, p t * (z t i : ℝ) = (x i : ℝ)) :
    x ∈ X ∧ c x ≤ ∑ t, p t * c (z t) := by
  classical
  obtain ⟨t₀,_,_⟩ := exists_ne_zero_of_sum_ne_zero (unit.trans_ne one_ne_zero)
  obtain ⟨l,U,_,box⟩ := sample_box (fun t : ULift.{u} β => z t.down)
    (fun t => mem t.down) (mem t₀)
  choose A hA using fun t : β => box (ULift.up t)
  let C := fun t => (A t).val
  have rep (t) : point l (tag U) (C t) = z t := hA t
  let q := fun i => (x i - l i).toNat
  have diff (i) :
      ∑ t, p t * (counts (tag U) (C t) i : ℝ) = ((x i - l i : ℤ) : ℝ) := by
    have mean := avg i
    simp only [← rep,point,Int.cast_add,Int.cast_natCast,mul_add,sum_add_distrib,
      ← sum_mul,unit,one_mul] at mean
    rw [Int.cast_sub]
    exact eq_sub_of_add_eq' mean
  have low (i) : 0 ≤ x i - l i := by
    have h : (0 : ℝ) ≤ ((x i - l i : ℤ) : ℝ) := (diff i) ▸
      sum_nonneg (fun t _ => mul_nonneg (nn t) (Nat.cast_nonneg _))
    exact_mod_cast h
  have means (i) : ∑ t, p t * (counts (tag U) (C t) i : ℝ) = (q i : ℝ) := by
    rw [diff,← Int.toNat_of_nonneg (low i),Int.cast_natCast]
  obtain ⟨D,hD,eq,price⟩ := ((m.lift l (tag U)).projected (tag U)).weighted
    C (fun t => (A t).property) p nn unit q means
  have pt : point l (tag U) D = x := by
    funext i
    rw [point,eq,show q i = (x i - l i).toNat from rfl,Int.toNat_of_nonneg (low i)]
    exact add_sub_cancel _ _
  refine ⟨pt ▸ mem_family.mp hD,?_⟩
  simpa only [pt,rep] using price

/-- Corollary 9, first assertion. Every lattice point of the real convex
hull of the exact-fibre minimizers is an exact-fibre minimizer. -/
theorem grid_saturated (m : MConvex X c) {x : ι → ℤ}
    (h : gridReal x ∈ gridHull X c w s) : x ∈ gridOpt X c w s := by
  obtain ⟨τ,inst,p,y,nn,unit,mem,mean⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose z hz rep using mem
  have avg (i) : ∑ t, p t * (z t i : ℝ) = (x i : ℝ) := by
    have hi := congrFun mean i
    rw [Finset.sum_apply] at hi
    simpa only [Pi.smul_apply,smul_eq_mul,← rep,gridReal] using hi
  obtain ⟨hx,le⟩ := grid_jensen m z (fun t => (hz t).1) p nn unit avg
  refine ⟨hx,grid_mean_weight z p unit (fun t => (hz t).2.1) avg,?_⟩
  intro y hy ey
  calc
    c x ≤ ∑ t, p t * c (z t) := le
    _ ≤ ∑ t, p t * c y := sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left ((hz t).2.2 y hy ey) (nn t)
    _ = c y := by rw [← sum_mul,unit,one_mul]

end X09
end
