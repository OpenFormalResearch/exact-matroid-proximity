module
public import EF.Walk

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset
open scoped Classical
universe u v
variable {ι : Type u} [DecidableEq ι] {α : Type v}

def move (x : ι → ℤ) (i j k : ι) :=
  x k - (if k = i then 1 else 0) + (if k = j then 1 else 0)

/-- Exchange on an integer domain, with its finite real costs given on
the domain only. The domain itself can be infinite. -/
def MConvex (X : Set (ι → ℤ)) (c : (ι → ℤ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ i, y i < x i →
    ∃ j, x j < y j ∧ move x i j ∈ X ∧ move y j i ∈ X ∧
      c (move x i j) + c (move y j i) ≤ c x + c y

/-- A slot contributes a unit to its label. The lower bounds can be negative. -/
def point (l : ι → ℤ) (g : α → ι) (A : Finset α) (i : ι) : ℤ :=
  l i + counts g A i

def family [Fintype α] [DecidableEq α] (X : Set (ι → ℤ)) (l : ι → ℤ) (g : α → ι) :
    Finset (Finset α) :=
  univ.filter (fun A => point l g A ∈ X)

variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {l : ι → ℤ}
variable [DecidableEq α] {g : α → ι} {A B : Finset α} {e f : α}

theorem change (l : ι → ℤ) (g : α → ι) (a : e ∈ A) (b : f ∉ A) :
    point l g (insert f (A.erase e)) = move (point l g A) (g e) (g f) := by
  funext k
  have step := Push.swap g a b k
  unfold move point
  split_ifs at step ⊢ <;> omega

theorem same_change (l : ι → ℤ) (g : α → ι) (a : e ∈ A) (b : f ∉ A) (eq : g e = g f) :
    point l g (insert f (A.erase e)) = point l g A := by
  rw [change l g a b,eq]
  funext k
  simp [move]

theorem surplus (l : ι → ℤ) (g : α → ι) (eA : e ∈ A \ B)
    (absent : ¬∃ f ∈ B \ A, g f = g e) : point l g B (g e) < point l g A (g e) := by
  have ab : B.filter (fun f => g f = g e) ⊂ A.filter (fun f => g f = g e) := by
    constructor
    · intro f hf
      obtain ⟨b,eq⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨by_contra fun a => absent ⟨f,mem_sdiff.mpr ⟨b,a⟩,eq⟩,eq⟩
    intro sub
    obtain ⟨a,n⟩ := mem_sdiff.mp eA
    exact n (mem_filter.mp (sub (mem_filter.mpr ⟨a,rfl⟩))).1
  exact add_lt_add_right (Int.ofNat_lt.mpr (card_lt_card ab)) _

theorem witness {i : ι} (h : point l g A i < point l g B i) :
    ∃ f ∈ B \ A, g f = i := by
  by_contra ne
  have sub : B.filter (fun f => g f = i) ⊆ A.filter (fun f => g f = i) := by
    intro f hf
    obtain ⟨b,eq⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨by_contra fun a => ne ⟨f,mem_sdiff.mpr ⟨b,a⟩,eq⟩,eq⟩
  exact h.not_ge (add_le_add_right (Int.ofNat_le.mpr (card_le_card sub)) _)

variable [Fintype α]

theorem mem_family : A ∈ family X l g ↔ point l g A ∈ X := by
  simp [family]

/-- The exchange axiom for arbitrary named copies follows from the raw
integer exchange axiom. No constant-sum hypothesis is required. -/
theorem MConvex.lift (m : MConvex X c) (l : ι → ℤ) (g : α → ι) :
    Valued (family X l g) (fun A => c (point l g A)) := by
  intro A ha B hb e he
  dsimp only
  rw [mem_family] at ha hb
  obtain ⟨ea,eb⟩ := mem_sdiff.mp he
  by_cases h : ∃ f ∈ B \ A, g f = g e
  · obtain ⟨f,hf,eq⟩ := h
    obtain ⟨fb,fa⟩ := mem_sdiff.mp hf
    refine ⟨f,hf,?_⟩
    rw [mem_family,mem_family,same_change l g ea fa eq.symm,same_change l g fb eb eq]
    exact ⟨ha,hb,le_rfl⟩
  obtain ⟨j,low,r,s,b⟩ := m _ ha _ hb _ (surplus l g he h)
  obtain ⟨f,hf,eq⟩ := witness low
  obtain ⟨fb,fa⟩ := mem_sdiff.mp hf
  refine ⟨f,hf,?_⟩
  rw [mem_family,mem_family,change l g ea fa,change l g fb eb,eq]
  exact ⟨r,s,b⟩

end EF.Grid
end
