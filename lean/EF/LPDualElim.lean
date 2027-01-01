module
public import EF.LPDefs

/-!
# A finite alternative for real linear inequalities

Eliminate the coordinates of a price vector one at a time. Each new
inequality is recorded by its nonnegative multiplier on the original
rows. Thus after the last elimination we need only the assumption on
nonnegative multipliers annihilating all columns.
-/
@[expose] public section
noncomputable section
namespace EF.LP.Dual
open Finset EF.Measure
open scoped Classical
universe u v
variable {τ : Type u} {δ : Type v}

/-- Intersect a finite list of lower and upper constraints, including
the two cases with no constraints on one side. -/
theorem interval {ι : Type u} (L U : Finset ι) (l u : ι → ℝ)
    (sep : ∀ x ∈ L, ∀ y ∈ U, l x ≤ u y) :
    ∃ z : ℝ, (∀ x ∈ L, l x ≤ z) ∧ (∀ y ∈ U, z ≤ u y) := by
  by_cases hl : L.Nonempty
  · obtain ⟨x,hx,top⟩ := L.exists_max_image l hl
    exact ⟨l x,top,sep x hx⟩
  by_cases hu : U.Nonempty
  · obtain ⟨y,_,bot⟩ := U.exists_min_image u hu
    exact ⟨u y,fun x hx ↦ (hl ⟨x,hx⟩).elim,bot⟩
  exact ⟨0,fun x hx ↦ (hl ⟨x,hx⟩).elim,fun y hy ↦ (hu ⟨y,hy⟩).elim⟩

theorem coordinate {ι : Type u} (P : Finset ι) (f g : ι → ℝ)
    (hz : ∀ x ∈ P, f x = 0 → 0 ≤ g x)
    (pair : ∀ x ∈ P, ∀ y ∈ P, 0 < f x → f y < 0 →
      0 ≤ (-f y)*g x + f x*g y) :
    ∃ z : ℝ, ∀ x ∈ P, 0 ≤ g x + z*f x := by
  let L := P.filter (fun x ↦ 0 < f x)
  let U := P.filter (fun x ↦ f x < 0)
  let l := fun x ↦ -g x / f x
  let u := fun x ↦ g x / (-f x)
  have sep : ∀ x ∈ L, ∀ y ∈ U, l x ≤ u y := by
    intro x hx y hy
    obtain ⟨xp,fx⟩ := mem_filter.mp hx
    obtain ⟨yp,fy⟩ := mem_filter.mp hy
    apply (div_le_div_iff₀ fx (neg_pos.mpr fy)).mpr
    linarith only [pair x xp y yp fx fy]
  obtain ⟨z,lo,hi⟩ := interval L U l u sep
  refine ⟨z,fun x hx ↦ ?_⟩
  rcases lt_trichotomy (f x) 0 with neg | zero | pos
  · have h := (le_div_iff₀ (neg_pos.mpr neg)).mp (hi x (mem_filter.mpr ⟨hx,neg⟩))
    linarith only [h]
  · rw [zero,mul_zero,add_zero]
    exact hz x hx zero
  have h := (div_le_iff₀ pos).mp (lo x (mem_filter.mpr ⟨hx,pos⟩))
  linarith only [h]

variable [Fintype τ]

def blend (u v : ℝ) (x y : τ → ℝ) (i : τ) := u*x i + v*y i

theorem avg_blend (u v : ℝ) (x y g : τ → ℝ) :
    avg (blend u v x y) g = u * avg x g + v * avg y g := by
  simp only [avg,blend,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

/-- The remaining inequality evaluated on a multiplier row r. -/
def value (g : τ → ℝ) (v : δ → τ → ℝ) (D : Finset δ) (t : δ → ℝ)
    (r : τ → ℝ) : ℝ :=
  avg r g + ∑ a ∈ D, t a * avg r (v a)

theorem value_blend (g : τ → ℝ) (v : δ → τ → ℝ) (D : Finset δ) (t : δ → ℝ)
    (a b : ℝ) (x y : τ → ℝ) :
    value g v D t (blend a b x y) = a * value g v D t x + b * value g v D t y := by
  have e : ∑ i ∈ D, t i * avg (blend a b x y) (v i) =
      a * (∑ i ∈ D, t i * avg x (v i)) + b * (∑ i ∈ D, t i * avg y (v i)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [avg_blend]
    ring
  rw [value,value,value,avg_blend,e]
  ring

theorem value_insert (g : τ → ℝ) (v : δ → τ → ℝ) {D : Finset δ} {a : δ}
    (ha : a ∉ D) (t : δ → ℝ) (z : ℝ) (r : τ → ℝ) :
    value g v (insert a D) (Function.update t a z) r =
      value g v D t r + z * avg r (v a) := by
  have e : ∑ i ∈ D, Function.update t a z i * avg r (v i) =
      ∑ i ∈ D, t i * avg r (v i) := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (show i ≠ a from fun h ↦ ha (h ▸ hi))]
  rw [value,value,sum_insert ha,Function.update_self,e]
  ring

/-- Rows are multipliers on the original inequalities. Eliminated
coordinates have zero average on every remaining row. -/
theorem eliminate (g : τ → ℝ) (v : δ → τ → ℝ)
    (test : ∀ r : τ → ℝ, (∀ i, 0 ≤ r i) → (∀ a, avg r (v a) = 0) → 0 ≤ avg r g)
    (D : Finset δ) :
    ∀ P : Finset (τ → ℝ), (∀ r ∈ P, (∀ i, 0 ≤ r i) ∧ ∀ a ∉ D, avg r (v a) = 0) →
      ∃ t : δ → ℝ, ∀ r ∈ P, 0 ≤ value g v D t r := by
  induction D using Finset.induction_on with
  | empty =>
    intro P valid
    refine ⟨0,fun r hr ↦ ?_⟩
    rw [value,sum_empty,add_zero]
    exact test r (valid r hr).1 (fun a ↦ (valid r hr).2 a (notMem_empty _))
  | @insert a D ha ih =>
    intro P valid
    let f := fun r ↦ avg r (v a)
    let Z := P.filter fun x ↦ f x = 0
    let L := P.filter fun x ↦ 0 < f x
    let U := P.filter fun x ↦ f x < 0
    let mix := fun z : (τ → ℝ) × (τ → ℝ) ↦ blend (-f z.2) (f z.1) z.1 z.2
    let Q := Z ∪ (L ×ˢ U).image mix
    have ok : ∀ r ∈ Q, (∀ i, 0 ≤ r i) ∧ ∀ j ∉ D, avg r (v j) = 0 := by
      intro r hr
      rcases mem_union.mp hr with zz | lu
      · obtain ⟨rp,fr⟩ := mem_filter.mp zz
        refine ⟨(valid r rp).1,fun j hj ↦ ?_⟩
        by_cases eq : j = a
        · subst j
          exact fr
        exact (valid r rp).2 j (by simp [eq,hj])
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp lu
      obtain ⟨xl,yu⟩ := mem_product.mp hxy
      obtain ⟨xp,fx⟩ := mem_filter.mp xl
      obtain ⟨yp,fy⟩ := mem_filter.mp yu
      refine ⟨fun i ↦ add_nonneg (mul_nonneg (neg_pos.mpr fy).le ((valid x xp).1 i))
        (mul_nonneg fx.le ((valid y yp).1 i)),fun j hj ↦ ?_⟩
      change avg (blend (-f y) (f x) x y) (v j) = 0
      rw [avg_blend]
      by_cases eq : j = a
      · subst j
        unfold f
        ring
      have outside : j ∉ insert a D := by simp [eq,hj]
      rw [(valid x xp).2 j outside,(valid y yp).2 j outside,mul_zero,mul_zero,add_zero]
    obtain ⟨t,good⟩ := ih Q ok
    have hz : ∀ x ∈ P, f x = 0 → 0 ≤ value g v D t x :=
      fun x hx h ↦ good x (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h⟩)))
    have pair : ∀ x ∈ P, ∀ y ∈ P, 0 < f x → f y < 0 →
        0 ≤ (-f y)*value g v D t x + f x*value g v D t y := by
      intro x xp y yp fx fy
      rw [← value_blend]
      refine good _ (mem_union.mpr (Or.inr (mem_image.mpr ⟨(x,y),?_,rfl⟩)))
      exact mem_product.mpr ⟨mem_filter.mpr ⟨xp,fx⟩,mem_filter.mpr ⟨yp,fy⟩⟩
    obtain ⟨z,feasible⟩ := coordinate P f (value g v D t) hz pair
    refine ⟨Function.update t a z,fun x hx ↦ ?_⟩
    rw [value_insert g v ha]
    exact feasible x hx

/-- A finite alternative in the sign convention needed for minimizing
a linearly adjusted cost. -/
theorem farkas [Fintype δ] (g : τ → ℝ) (v : δ → τ → ℝ)
    (test : ∀ r : τ → ℝ, (∀ i, 0 ≤ r i) → (∀ a, avg r (v a) = 0) → 0 ≤ avg r g) :
    ∃ t : δ → ℝ, ∀ i, 0 ≤ g i + ∑ a, t a * v a i := by
  let row := fun i j : τ ↦ if i = j then (1:ℝ) else 0
  have eval (i : τ) (h : τ → ℝ) : avg (row i) h = h i := by
    simp [avg,row,ite_mul]
  have valid : ∀ r ∈ univ.image row, (∀ i, 0 ≤ r i) ∧ ∀ a ∉ (univ : Finset δ), avg r (v a) = 0 := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    refine ⟨fun j ↦ ?_,fun a ha ↦ (ha (mem_univ a)).elim⟩
    unfold row
    split <;> simp
  obtain ⟨t,good⟩ := eliminate g v test univ _ valid
  refine ⟨t,fun i ↦ ?_⟩
  have h := good (row i) (mem_image.mpr ⟨i,mem_univ i,rfl⟩)
  simpa only [value,eval] using h

end EF.LP.Dual
end
