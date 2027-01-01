module
public import FC9Face
public import FC8Bound

@[expose] public section
noncomputable section
namespace X09
open Finset EF.Grid
open scoped Classical
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {δ : Type v}
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ} {s : δ → ℤ}
variable {x y : ι → ℤ} {E : Set (ι → ℝ)}

/-- Positive scaling and a linear price preserve integer exchange. -/
theorem grid_tilt (m : MConvex X c) {B : ℝ} (hB : 0 ≤ B) (t : ι → ℝ) :
    MConvex X (fun z => B * c z + gridPrice t (gridReal z)) := by
  intro a ha b hb i hi
  obtain ⟨j,hj,u,v,low⟩ := m a ha b hb i hi
  have price : gridPrice t (gridReal (move a i j)) + gridPrice t (gridReal (move b j i)) =
      gridPrice t (gridReal a) + gridPrice t (gridReal b) := by
    simp only [gridPrice,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_add,← mul_add]
    congr 1
    unfold gridReal
    rw [← Int.cast_add,← Int.cast_add]
    congr 1
    unfold move
    ring
  refine ⟨j,hj,u,v,?_⟩
  dsimp only
  linarith only [price,mul_le_mul_of_nonneg_left low hB]

/-- A single perturbed exchange function keeps both endpoints tied.
Its corresponding sublevel on the fibre lies in the specified face. -/
theorem grid_restrict_face (m : MConvex X c) (fin : X.Finite)
    (h : IsExtreme ℝ (gridHull X c w s) E) (ce : Convex ℝ E)
    (hx : x ∈ gridOpt X c w s) (hy : y ∈ gridOpt X c w s)
    (ax : gridReal x ∈ E) (ay : gridReal y ∈ E) :
    ∃ f, MConvex X f ∧ f x = f y ∧ ∀ z ∈ X, weight w z = s → f z ≤ f x →
      z ∈ gridOpt X c w s ∧ gridReal z ∈ E := by
  let O := gridOpt X c w s
  have fo : O.Finite := fin.subset fun _ h => h.1
  let _ := fo.fintype
  let atoms (i : ↥O) := gridReal i.val
  obtain ⟨t,eq,inFace⟩ := grid_face_price h ce ax ay (z := atoms)
    (fun i => ⟨i.val,i.property,rfl⟩) ⟨⟨x,hx⟩,rfl⟩ ⟨⟨y,hy⟩,rfl⟩
  let a z := gridPrice t (gridReal z)
  let quote z := (a x - a z) / (c z - c x)
  obtain ⟨u,_,maxq⟩ := exists_max_image fin.toFinset quote ⟨x,fin.mem_toFinset.mpr hx.1⟩
  let B := max 0 (quote u) + 1
  have pos : 0 ≤ B := add_nonneg (le_max_left _ _) zero_le_one
  have tie : c x = c y := le_antisymm (hx.2.2 y hy.1 hy.2.1) (hy.2.2 x hx.1 hx.2.1)
  refine ⟨_,grid_tilt m pos t,by rw [tie,eq],?_⟩
  intro z hz ez cheap
  change B * c z + a z ≤ B * c x + a x at cheap
  have same : c x = c z := by
    rcases (hx.2.2 z hz ez).eq_or_lt with e|lt
    · exact e
    have b : quote z < B :=
      ((maxq z (fin.mem_toFinset.mpr hz)).trans (le_max_right 0 _)).trans_lt (lt_add_one _)
    have gt : a x - a z < B * (c z - c x) := (div_lt_iff₀ (sub_pos.mpr lt)).mp b
    linarith only [gt,cheap]
  have opt : z ∈ O := ⟨hz,ez,fun d hd ed => same.symm.trans_le (hx.2.2 d hd ed)⟩
  rw [same] at cheap
  exact ⟨opt,inFace ⟨z,opt⟩ (le_of_add_le_add_left cheap)⟩

variable [Fintype δ]

/-- In any face and toward any distinct optimal lattice point in it,
there is a nonzero bounded step in the coordinate box. -/
theorem grid_face_step (m : MConvex X c) (fin : X.Finite) (Δ : ℕ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (h : IsExtreme ℝ (gridHull X c w s) E) (ce : Convex ℝ E)
    (hx : x ∈ gridOpt X c w s) (hy : y ∈ gridOpt X c w s)
    (ax : gridReal x ∈ E) (ay : gridReal y ∈ E) (ne : x ≠ y) :
    ∃ z ∈ gridOpt X c w s, gridReal z ∈ E ∧ x ≠ z ∧
      (∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) ∧
      EF.Grid.dist x z ≤ (↑(2 * P (Fintype.card δ) Δ) : ℝ) := by
  obtain ⟨f,val,tie,safe⟩ := grid_restrict_face m fin h ce hx hy ax ay
  obtain ⟨n,p,path⟩ := val.path (2 * Δ) (grid_diam w Δ bd) hx.1 hy.1 hx.2.1 hy.2.1
  have one : 0 < n := by
    by_contra! bad
    exact ne (path.start.symm.trans ((congrArg p (by omega : 0 = n)).trans path.finish))
  obtain ⟨hz,ez⟩ := path.legal 1 one
  obtain ⟨opt,face⟩ := safe (p 1) hz ez (path.sublevel (f x) le_rfl tie.ge 1 one)
  have size := path.small 0 one
  rw [path.start] at size
  refine ⟨p 1,opt,face,?_,?_,size.2.trans (grid_bound X w Δ bd)⟩
  · intro eq
    have lo := size.1
    rw [eq] at lo
    norm_num [EF.Grid.dist] at lo
  intro i
  have a := path.monotone 0 1 (by omega) one i
  have b := path.monotone 1 n one le_rfl i
  rw [path.start] at a
  rw [path.finish] at b
  rcases le_total (x i) (y i) with lo|hi
  · exact ⟨(min_le_left _ _).trans (a.1 lo),(b.1 lo).trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans (b.2 hi),(a.2 hi).trans (le_max_left _ _)⟩

end X09
end
