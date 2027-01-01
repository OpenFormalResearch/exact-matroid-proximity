module
public import EF.GridVertex

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
universe u z
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {δ : Type z} [Fintype δ]
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ}
variable {b : δ → ℝ} {x : ι → ℝ} {s : δ → ℤ}

theorem MConvex.near_slot {α : Type u} [Fintype α] [DecidableEq α] {l : ι → ℤ} {g : α → ι}
    {p : ↥(family X l g) → ℝ} {A : Finset α} (m : MConvex X c)
    (h : LP.Vertex (fun C => c (point l g C)) (w ∘ g) (shifted l w b) p)
    (D d : ℕ) (diam : ∀ i j a, |w i a - w j a| ≤ (D : ℤ))
    (ha : A ∈ family X l g) (ea : weight w (point l g A) = s)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D) :
    ∃ z ∈ X, weight w z = s ∧ err (mean l g p) z ≤ (radius X w D d : ℝ) ∧
      c z ≤ c (point l g A) := by
  have meet := (target l g w A s).mpr ea
  let t := fun i => s i - weight w l i
  have near (i) : |shifted l w b i - (t i : ℝ)| ≤ (d : ℝ) * D := by
    rw [shifted,show (t i : ℝ) = (s i : ℝ) - weight w l i from Int.cast_sub _ _,
      sub_sub_sub_cancel_right]
    exact gap i
  obtain ⟨B,hb,hit,best,boundB⟩ := dictionaryProximity (m.lift l g) h D d
    (fun e f => diam (g e) (g f)) t ⟨A,ha,meet⟩ near
  exact ⟨point l g B,mem_family.mp hb,(target l g w B s).mp hit,
    (mean_contraction h.1.1.1 l g B).trans
      (boundB.trans (Nat.cast_le.mpr (radius_lift X l g w D d))),best A ha meet⟩

/-- From any prescribed extreme optimal mean of the finite-support LP to
an attaining integer optimum. The integer domain need not be bounded. -/
theorem MConvex.proximity (m : MConvex X c) (h : Vertex X c w b x)
    (D d : ℕ) (diam : ∀ i j a, |w i a - w j a| ≤ (D : ℤ))
    (reach : ∃ y ∈ X, weight w y = s)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D) :
    ∃ z ∈ X, weight w z = s ∧ Best X c w s z ∧
      (∑ i, |x i - (z i : ℝ)|) ≤ (radius X w D d : ℝ) := by
  apply attain x (radius X w D d) reach
  intro y hy ey
  obtain ⟨l,U,⟨A,ha,a⟩,p,hp,mean_eq⟩ := h.lift hy
  obtain ⟨z,hz,ez,small,cheap⟩ :=
    m.near_slot hp D d diam ha ((congrArg (weight w) a).trans ey) gap
  rw [mean_eq] at small
  exact ⟨z,hz,ez,small,cheap.trans_eq (congrArg c a)⟩

end EF.Grid
end
