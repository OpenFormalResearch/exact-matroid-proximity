module
public import X09Targets
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section
noncomputable section
namespace X09
open EF EF.LP Finset
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v}

/-- Explicit convex hull of indicators of all Mathlib bases, cut by Wu=b. -/
def feasible (M : Matroid α) (w : α → δ → ℤ) (b : δ → ℝ) : Set (α → ℝ) :=
  {x ∈ convexHull ℝ {z : α → ℝ | ∃ B : Finset α, M.IsBase ↑B ∧
      (fun e => if e ∈ B then (1 : ℝ) else 0) = z} |
    ∀ a, (∑ e, x e * (w e a : ℝ)) = b a}

theorem slice_iff (M : Matroid α) (w : α → δ → ℤ) (b : δ → ℝ) (x : α → ℝ) :
    x ∈ feasible M w b ↔ Slice M w b x := by
  classical
  let v : ↥(bases M) → α → ℝ := fun i => inc i.val
  have rng : {z : α → ℝ | ∃ B : Finset α, M.IsBase ↑B ∧
      (fun e => if e ∈ B then (1 : ℝ) else 0) = z} = Set.range v := by
    ext z
    constructor
    · rintro ⟨B,hB,e⟩
      exact ⟨⟨B,mem_bases.mpr hB⟩,e⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,mem_bases.mp i.property,hi⟩
  unfold feasible Slice
  rw [rng]
  apply and_congr_left'
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s,w',hn,hs,eq⟩ := hx
    let p := fun i => if i ∈ s then w' i else 0
    have support (f : ↥(bases M) → ℝ) :
        (∑ i, p i * f i) = ∑ i ∈ s, w' i * f i := by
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
      funext e
      unfold marginal Measure.avg
      rw [support]
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v] using congrFun eq e
  · rintro ⟨p,hp,hx⟩
    refine mem_convexHull_of_exists_fintype (s := Set.range v) p v hp.1 hp.2 (fun i => ⟨i,rfl⟩) ?_
    funext e
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,marginal,Measure.avg] using congrFun hx e

def face (M : Matroid α) (w : α → δ → ℤ) (c : α → ℝ) (b : δ → ℝ) : Set (α → ℝ) :=
  {x ∈ feasible M w b | ∀ y ∈ feasible M w b, (∑ e, x e * c e) ≤ ∑ e, y e * c e}

theorem optimal_vertex_mem_face {M : Matroid α} {w : α → δ → ℤ} {b : δ → ℝ}
    {x c : α → ℝ} (hx : x ∈ (feasible M w b).extremePoints ℝ)
    (opt : ∀ y ∈ feasible M w b, (∑ e, x e * c e) ≤ ∑ e, y e * c e) :
    x ∈ (face M w c b).extremePoints ℝ :=
  ⟨⟨hx.1,opt⟩, fun _ hy _ hz seg => hx.2 hy.1 hz.1 seg⟩

variable [Fintype δ]

/-- Linear theorem with Mathlib convex hull and extreme point conventions.
It suffices to be extreme among optimal LP marginals. -/
theorem optimal_face (M : Matroid α) (w : α → δ → ℤ) (c : α → ℝ)
    (b : δ → ℝ) (s : δ → ℤ) (Δ : ℕ) (hΔ : 0 < Δ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (reach : ∃ C : Finset α, M.IsBase ↑C ∧ ∀ a, (∑ e ∈ C, w e a) = s a)
    (x : α → ℝ) (hx : x ∈ (face M w c b).extremePoints ℝ) :
    ∃ B : Finset α, M.IsBase ↑B ∧ (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C : Finset α, M.IsBase ↑C → (∀ a, (∑ e ∈ C, w e a) = s a) →
        (∑ e ∈ B, c e) ≤ ∑ e ∈ C, c e) ∧
      (∑ e, |x e - (if e ∈ B then 1 else 0)|) ≤
        (↑(P (Fintype.card δ) Δ + 2 * L (Fintype.card δ) Δ * D b s Δ) : ℝ) := by
  refine targets M w c b s Δ hΔ bd reach x ((slice_iff M w b x).mp hx.1.1)
    (fun y hy => hx.1.2 y ((slice_iff M w b y).mpr hy)) ?_
  intro y z hy hz mid
  have fy := (slice_iff M w b y).mpr hy
  have fz := (slice_iff M w b z).mpr hz
  have avg : (∑ e, y e * c e) + (∑ e, z e * c e) = 2 * ∑ e, x e * c e := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun e _ => by rw [← add_mul,mid,mul_assoc]
  have oy : y ∈ face M w c b := by
    refine ⟨fy, fun u hu => le_trans ?_ (hx.1.2 u hu)⟩
    linarith only [avg,hx.1.2 z fz]
  have oz : z ∈ face M w c b := by
    refine ⟨fz, fun u hu => le_trans ?_ (hx.1.2 u hu)⟩
    linarith only [avg,hx.1.2 y fy]
  have seg : x ∈ openSegment ℝ y z := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext e
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mid e]
  exact congrFun (hx.2 oy oz seg)

/-- The paper's linear theorem at a specified optimal vertex of the slice. -/
theorem optimal_vertex (M : Matroid α) (w : α → δ → ℤ) (c : α → ℝ)
    (b : δ → ℝ) (s : δ → ℤ) (Δ : ℕ) (hΔ : 0 < Δ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (reach : ∃ C : Finset α, M.IsBase ↑C ∧ ∀ a, (∑ e ∈ C, w e a) = s a)
    (x : α → ℝ) (hx : x ∈ (feasible M w b).extremePoints ℝ)
    (opt : ∀ y ∈ feasible M w b, (∑ e, x e * c e) ≤ ∑ e, y e * c e) :
    ∃ B : Finset α, M.IsBase ↑B ∧ (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C : Finset α, M.IsBase ↑C → (∀ a, (∑ e ∈ C, w e a) = s a) →
        (∑ e ∈ B, c e) ≤ ∑ e ∈ C, c e) ∧
      (∑ e, |x e - (if e ∈ B then 1 else 0)|) ≤
        (↑(P (Fintype.card δ) Δ + 2 * L (Fintype.card δ) Δ * D b s Δ) : ℝ) :=
  optimal_face M w c b s Δ hΔ bd reach x (optimal_vertex_mem_face hx opt)

/-- Direct use of the original same-target endpoint, but with Mathlib
convex hull and extreme points. The bound also allows Δ=0. -/
theorem exact_optimization (M : Matroid α) (w : α → δ → ℤ) (c : α → ℝ)
    (s : δ → ℤ) (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (reach : ∃ C : Finset α, M.IsBase ↑C ∧ ∀ a, (∑ e ∈ C, w e a) = s a)
    (x : α → ℝ) (hx : x ∈ (feasible M w (fun a => (s a : ℝ))).extremePoints ℝ)
    (opt : ∀ y ∈ feasible M w (fun a => (s a : ℝ)), (∑ e, x e * c e) ≤ ∑ e, y e * c e) :
    ∃ B : Finset α, M.IsBase ↑B ∧ (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C : Finset α, M.IsBase ↑C → (∀ a, (∑ e ∈ C, w e a) = s a) →
        (∑ e ∈ B, c e) ≤ ∑ e ∈ C, c e) ∧
      (∑ e, |x e - (if e ∈ B then 1 else 0)|) ≤ (P (Fintype.card δ) Δ : ℝ) := by
  let b := fun a => (s a : ℝ)
  have ext (y z : α → ℝ) (hy : Slice M w b y) (hz : Slice M w b z)
      (mid : ∀ e, y e + z e = 2 * x e) : ∀ e, y e = x e := by
    have seg : x ∈ openSegment ℝ y z := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      funext e
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [mid e]
    exact congrFun (hx.2 ((slice_iff M w b y).mpr hy) ((slice_iff M w b z).mpr hz) seg)
  obtain ⟨B,hB,hit,low,dist⟩ := EF.LP.exact_optimization M w c s Δ bd reach x
    ((slice_iff M w b x).mp hx.1) (fun y hy => opt y ((slice_iff M w b y).mpr hy)) ext
  rw [radius_eq, mul_zero, add_zero] at dist
  exact ⟨B,hB,hit,low,dist⟩

end X09
