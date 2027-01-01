module
public import X09Polytope
public import EF.GridProximity

@[expose] public section
noncomputable section
namespace X09
open EF Finset EF.Measure
universe u v
variable {ι : Type u} {δ : Type v}

/-- The real points represented by the integer domain. -/
def gridPoints (X : Set (ι → ℤ)) : Set (ι → ℝ) :=
  Set.range (fun z : ↥X => fun i => (z.val i : ℝ))

/-- On a finite domain, distributions on points give the whole convex hull. -/
theorem grid_hull_iff (X : Set (ι → ℤ)) [Fintype ↥X] (x : ι → ℝ) :
    x ∈ convexHull ℝ (gridPoints X) ↔
      ∃ p : ↥X → ℝ, LP.Feas (fun z i => (z.val i : ℝ)) x p := by
  classical
  let v : ↥X → ι → ℝ := fun z i => (z.val i : ℝ)
  constructor
  · intro hx
    change x ∈ convexHull ℝ (Set.range v) at hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s,w,hn,hs,eq⟩ := hx
    let p := fun i => if i ∈ s then w i else 0
    have support (f : ↥X → ℝ) :
        (∑ i, p i * f i) = ∑ i ∈ s, w i * f i := by
      rw [← sum_subset (subset_univ s) (f := fun i => p i * f i)
        (fun i _ h => by simp [p,h])]
      exact sum_congr rfl fun i hi => by simp [p,hi]
    refine ⟨p,⟨?_,?_⟩,?_⟩
    · intro i
      by_cases hi : i ∈ s
      · simpa [p,hi] using hn i hi
      · simp [p,hi]
    · simpa only [mul_one] using (support (fun _ => 1)).trans (by simp [hs])
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at eq
      intro i
      unfold avg
      rw [support]
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v] using congrFun eq i
  · rintro ⟨p,hp,hx⟩
    refine mem_convexHull_of_exists_fintype p v hp.1 hp.2 (fun i => ⟨i,rfl⟩) ?_
    funext i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,avg] using hx i

/-- Expected costs at a prescribed mean, before any weight restriction. -/
def gridCosts (X : Set (ι → ℤ)) [Fintype ↥X] (c : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    Set ℝ :=
  {a | ∃ p : ↥X → ℝ, LP.Feas (fun z i => (z.val i : ℝ)) x p ∧
    avg p (fun z => c z.val) = a}

/-- The lower convex extension is used only on the convex hull. -/
def gridEnvelope (X : Set (ι → ℤ)) [Fintype ↥X] (c : (ι → ℤ) → ℝ) (x : ι → ℝ) : ℝ :=
  sInf (gridCosts X c x)

theorem grid_envelope_min (X : Set (ι → ℤ)) [Fintype ↥X] (c : (ι → ℤ) → ℝ)
    {x : ι → ℝ} (hx : x ∈ convexHull ℝ (gridPoints X)) :
    IsLeast (gridCosts X c x) (gridEnvelope X c x) := by
  obtain ⟨p,hp⟩ := (grid_hull_iff X x).mp hx
  let v : ↥X → ι → ℝ := fun z i => (z.val i : ℝ)
  let f : ↥X → ℝ := fun z => c z.val
  obtain ⟨q,hq,hmin⟩ := (LP.Existence.compact_feas v x).exists_isMinOn
    ⟨p,hp⟩ (avg_continuous f).continuousOn
  have least : IsLeast (gridCosts X c x) (avg q f) := by
    refine ⟨⟨q,hq,rfl⟩,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact hmin hr
  rw [gridEnvelope, least.csInf_eq]
  exact least

variable [Fintype ι]

/-- Explicit real linear equations on the mean. -/
def gridSlice (X : Set (ι → ℤ)) (w : ι → δ → ℤ) (b : δ → ℝ) : Set (ι → ℝ) :=
  {x ∈ convexHull ℝ (gridPoints X) | ∀ k, (∑ i, x i * (w i k : ℝ)) = b k}

/-- The minimizers in mean space, prior to taking extreme points. -/
def gridFace (X : Set (ι → ℤ)) [Fintype ↥X] (c : (ι → ℤ) → ℝ)
    (w : ι → δ → ℤ) (b : δ → ℝ) : Set (ι → ℝ) :=
  {x ∈ gridSlice X w b | ∀ y ∈ gridSlice X w b, gridEnvelope X c x ≤ gridEnvelope X c y}

theorem grid_moment {σ : Type u} [Fintype σ] (z : σ → ι → ℤ) (p : σ → ℝ)
    (w : ι → δ → ℤ) {x : ι → ℝ}
    (hx : ∀ i, avg p (fun j => (z j i : ℝ)) = x i) (k : δ) :
    avg p (fun j => (Grid.weight w (z j) k : ℝ)) = ∑ i, x i * (w i k : ℝ) := by
  simp only [avg, Grid.weight, Int.cast_sum, Int.cast_mul, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_mul, ← hx i]; rfl

/-- Repeated points in a finite-sample law can be pooled without changing
its mean or cost. The converse uses the points themselves as the samples. -/
theorem grid_law_iff (X : Set (ι → ℤ)) [Fintype ↥X] (c : (ι → ℤ) → ℝ)
    (w : ι → δ → ℤ) (b : δ → ℝ) (x : ι → ℝ) (a : ℝ) :
    Grid.Law X c w b x a ↔ x ∈ gridSlice X w b ∧ a ∈ gridCosts X c x := by
  classical
  constructor
  · rintro ⟨σ,inst,z,p,mem,hp,hw,hx,ha⟩
    let g : σ → ↥X := fun j => ⟨z j,mem j⟩
    have hf : LP.Feas (fun j : ↥X => fun i => (j.val i : ℝ)) x (pool g p) := by
      refine ⟨⟨pool_nonneg g hp.1,(pool_total g p).trans hp.2⟩,?_⟩
      intro i
      rw [pooled]
      exact hx i
    refine ⟨⟨(grid_hull_iff X x).mpr ⟨_,hf⟩,?_⟩,⟨_,hf,?_⟩⟩
    · intro k
      exact (grid_moment z p w hx k).symm.trans (hw k)
    rw [pooled]
    exact ha
  · rintro ⟨⟨_,hw⟩,p,hp,ha⟩
    refine ⟨↥X,inferInstance,Subtype.val,p,Subtype.property,hp.1,?_,hp.2,ha⟩
    exact fun k => (grid_moment Subtype.val p w hp.2 k).trans (hw k)

end X09
end
