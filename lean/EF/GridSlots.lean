module
public import EF.GridLift

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset
open scoped Classical
universe u v
variable {ι : Type u} [DecidableEq ι] [Fintype ι]
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {l x y : ι → ℤ}

abbrev Slots (U : ι → ℕ) := (i : ι) × Fin (U i)

def tag (U : ι → ℕ) (e : Slots U) : ι := e.1

theorem full (U : ι → ℕ) (i : ι) : counts (tag U) univ i = U i := by
  rw [counts,card_filter,Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp [tag]
  · intro j _ ne
    simp [tag,ne]
  simp

theorem encode {U : ι → ℕ} (lo : ∀ i, l i ≤ x i) (hi : ∀ i, x i ≤ l i + U i) :
    ∃ A : Finset (Slots U), point l (tag U) A = x := by
  have sel (i : ι) : ∃ S ⊆ univ.filter (fun e => tag U e = i),
      S.card = (x i - l i).toNat := by
    apply exists_subset_card_eq
    change (x i - l i).toNat ≤ counts (tag U) univ i
    rw [full]
    have := hi i
    omega
  choose S sub size using sel
  refine ⟨univ.biUnion S,?_⟩
  funext i
  have lab (j : ι) {e : Slots U} (h : e ∈ S j) := (mem_filter.mp (sub j h)).2
  have part : (univ.biUnion S).filter (fun e => tag U e = i) = S i := by
    ext e
    constructor
    · intro h
      obtain ⟨b,a⟩ := mem_filter.mp h
      obtain ⟨j,_,s⟩ := mem_biUnion.mp b
      rwa [← (lab j s).symm.trans a]
    intro h
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,h⟩,lab i h⟩
  rw [point,counts,part,size,Int.toNat_of_nonneg (sub_nonneg.mpr (lo i))]
  omega

theorem fits (l : ι → ℤ) (U : ι → ℕ) (A : Finset (Slots U)) (i : ι) :
    l i ≤ point l (tag U) A i ∧ point l (tag U) A i ≤ l i + U i := by
  have le : counts (tag U) A i ≤ counts (tag U) univ i :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  rw [full] at le
  unfold point
  omega

/-- Every finite domain has a single finite slot representation with
all its integer points realized. Empty domains are allowed. -/
theorem MConvex.finite_lift (m : MConvex X c) (fin : X.Finite) :
    ∃ (l : ι → ℤ) (U : ι → ℕ),
      Valued (family X l (tag U)) (fun A => c (point l (tag U) A)) ∧
      ∀ x, x ∈ X ↔ ∃ A ∈ family X l (tag U), point l (tag U) A = x := by
  let S := insert (0 : ι → ℤ) fin.toFinset
  have ne : S.Nonempty := ⟨0,mem_insert_self _ _⟩
  have bounds (i : ι) : ∃ l : ℤ, ∃ U : ℕ, ∀ x ∈ X, l ≤ x i ∧ x i ≤ l + U := by
    obtain ⟨a,_,low⟩ := exists_min_image S (fun x => x i) ne
    obtain ⟨b,_,high⟩ := exists_max_image S (fun x => x i) ne
    refine ⟨a i,(b i-a i).toNat,?_⟩
    intro x hx
    have xs : x ∈ S := mem_insert_of_mem (fin.mem_toFinset.mpr hx)
    have hi := high x xs
    exact ⟨low x xs,by omega⟩
  choose l U fit using bounds
  refine ⟨l,U,m.lift _ _,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨A,eq⟩ := encode (l := l) (U := U) (x := x)
      (fun i => (fit i x hx).1) (fun i => (fit i x hx).2)
    exact ⟨A,mem_family.mpr (eq.symm ▸ hx),eq⟩
  rintro ⟨A,ha,rfl⟩
  exact mem_family.mp ha

def floor (x y : ι → ℤ) (i : ι) := min (x i) (y i)

def width (x y : ι → ℤ) (i : ι) := (max (x i) (y i) - floor x y i).toNat

/-- Pairwise truncation suffices to connect arbitrary endpoints. -/
theorem endpoints (hx : x ∈ X) (hy : y ∈ X) :
    ∃ A ∈ family X (floor x y) (tag (width x y)),
    ∃ B ∈ family X (floor x y) (tag (width x y)),
      point (floor x y) (tag (width x y)) A = x ∧
      point (floor x y) (tag (width x y)) B = y := by
  obtain ⟨A,a⟩ := encode (l := floor x y) (U := width x y) (x := x)
    (fun i => min_le_left _ _) (fun i => by unfold width floor; omega)
  obtain ⟨B,b⟩ := encode (l := floor x y) (U := width x y) (x := y)
    (fun i => min_le_right _ _) (fun i => by unfold width floor; omega)
  exact ⟨A,mem_family.mpr (a.symm ▸ hx),B,mem_family.mpr (b.symm ▸ hy),a,b⟩

end EF.Grid
end
