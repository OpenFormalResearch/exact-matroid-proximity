module
public import EF.WalkExpose

@[expose] public section
noncomputable section
namespace EF.LP.Walk
open Finset
universe u v
variable {α : Type u} [DecidableEq α] {δ : Type v}
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {w : α → δ → ℤ} {s : δ → ℤ} {A B C Z : Finset α}

structure First (𝓑 : Finset (Finset α)) (c : Finset α → ℝ)
    (w : α → δ → ℤ) (s : δ → ℤ) (A Z B : Finset α) : Prop where
  member : Z ∈ 𝓑
  exact : hits w s Z
  between : Between A Z B
  move : A ≠ Z
  minimum : ∀ C ∈ 𝓑, hits w s C → Between A C B → A ≠ C → slope c A Z ≤ slope c A C

/-- Every further chord starting at Z has slope at least that of A to Z. -/
theorem First.future [Fintype α] (first : First 𝓑 c w s A Z B) (hc : C ∈ 𝓑) (ec : hits w s C)
    (next : Between Z C B) (move : Z ≠ C) : slope c A Z ≤ slope c Z C := by
  have p := positive first.move
  have q := positive move
  obtain ⟨ac,sum⟩ := first.between.right next
  have t : 0 < len A C := by rw [← sum]; exact add_pos p q
  have ne : A ≠ C := fun h => t.ne' (by rw [← h,self])
  have lo := (le_div_iff₀ t).mp (first.minimum C hc ec ac ne)
  rw [← sum,mul_add,slope_eq c first.move] at lo
  exact (le_div_iff₀ q).mpr (by linarith only [lo])

variable [Fintype α] [Fintype δ]

/-- Minimize the cost slope first and then the chord length. The second
criterion makes the chosen chord strictly cheaper in slope than all its
own proper initial subchords. -/
theorem firstStep (val : Valued 𝓑 c) (D : ℕ)
    (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    (ha : A ∈ 𝓑) (hb : B ∈ 𝓑) (ea : hits w s A) (eb : hits w s B) (ab : A ≠ B) :
    ∃ Z, First 𝓑 c w s A Z B ∧ len A Z ≤ bound 𝓑 w D := by
  classical
  let T := 𝓑.filter (fun C => hits w s C ∧ Between A C B ∧ A ≠ C)
  have b : B ∈ T := mem_filter.mpr ⟨hb,eb,by simp [Between,self],ab⟩
  obtain ⟨X,hx,low⟩ := exists_min_image T (slope c A) ⟨B,b⟩
  let same := T.filter (fun C => slope c A C = slope c A X)
  have x : X ∈ same := mem_filter.mpr ⟨hx,rfl⟩
  obtain ⟨Z,hz,best⟩ := exists_min_image same (len A) ⟨X,x⟩
  obtain ⟨tz,eq⟩ := mem_filter.mp hz
  obtain ⟨mz,ez,bet,az⟩ := mem_filter.mp tz
  refine ⟨Z,⟨mz,ez,bet,az,fun C hc ec ac na =>
    eq.trans_le (low C (mem_filter.mpr ⟨hc,ec,ac,na⟩))⟩,?_⟩
  apply short val D diam ha mz ea ez az
  intro C hc ec ac na nz
  have ct : C ∈ T := mem_filter.mpr ⟨hc,ec,bet.left ac,na⟩
  rw [eq]
  refine lt_of_le_of_ne (low C ct) fun h => ?_
  have bound := best C (mem_filter.mpr ⟨ct,h.symm⟩)
  unfold Between at ac
  linarith only [bound,ac,positive nz]

/-- A best conformal descent slope, from any cheaper endpoint. -/
theorem descent (val : Valued 𝓑 c) (D : ℕ)
    (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    (ha : A ∈ 𝓑) (hb : B ∈ 𝓑) (ea : hits w s A) (eb : hits w s B) (cheap : c B < c A) :
    ∃ Z ∈ 𝓑, hits w s Z ∧ A ∩ B ⊆ Z ∧ Z ⊆ A ∪ B ∧
      c Z < c A ∧ len A Z ≤ bound 𝓑 w D ∧ slope c A Z ≤ slope c A B := by
  have ab : A ≠ B := fun h => cheap.ne (congrArg c h.symm)
  obtain ⟨Z,h,short⟩ := firstStep val D diam ha hb ea eb ab
  obtain ⟨lo,hi⟩ := between_iff.mp h.between
  have cmp := h.minimum B hb eb (by simp [Between,self]) ab
  have neg : slope c A B < 0 := div_neg_of_neg_of_pos (sub_neg.mpr cheap) (positive ab)
  have d := mul_neg_of_neg_of_pos (cmp.trans_lt neg) (positive h.move)
  rw [slope_eq c h.move] at d
  exact ⟨Z,h.member,h.exact,lo,hi,sub_neg.mp d,short,cmp⟩

/-- Testing only the specified neighborhood suffices for global
optimality on an exact weight fibre. -/
theorem local_iff_global (val : Valued 𝓑 c) (D : ℕ)
    (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    (ha : A ∈ 𝓑) (ea : hits w s A) :
    (∀ Z ∈ 𝓑, hits w s Z → len A Z ≤ bound 𝓑 w D → c A ≤ c Z) ↔
      ∀ B ∈ 𝓑, hits w s B → c A ≤ c B := by
  constructor
  · intro test B hb eb
    by_contra! bad
    obtain ⟨Z,hz,ez,_,_,cheap,d,_⟩ := descent val D diam ha hb ea eb bad
    exact cheap.not_ge (test Z hz ez d)
  exact fun all Z hz ez _ => all Z hz ez

end EF.LP.Walk
end
