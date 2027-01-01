module
public import EF.GridSelection

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {δ : Type v} [Fintype δ]
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ} {s t : δ → ℤ}
variable {x : ι → ℤ}

/-- Integer sensitivity from a prescribed optimum of one fibre. For the
second fibre only nonemptiness is needed. -/
theorem MConvex.sensitivity (m : MConvex X c) (D d : ℕ)
    (diam : ∀ i j a, |w i a - w j a| ≤ (D : ℤ))
    (hx : x ∈ X) (ex : weight w x = s) (best : Best X c w s x)
    (reach : ∃ y ∈ X, weight w y = t)
    (gap : ∀ a, |s a - t a| ≤ (d : ℤ) * D) :
    ∃ z ∈ X, weight w z = t ∧ Best X c w t z ∧
      dist x z ≤ (radius X w D 0 : ℝ) + (radius X w D d : ℝ) := by
  rw [← Nat.cast_add]
  apply attain (fun i => (x i : ℝ)) _ reach
  intro y hy ey
  obtain ⟨A,ha,B,hb,a,b⟩ := endpoints hx hy
  let g := tag (width x y)
  let l := floor x y
  let v := w ∘ g
  let r (u : δ → ℤ) i := u i - weight w l i
  have ea := (target l g w A s).mpr ((congrArg (weight w) a).trans ex)
  have eb := (target l g w B t).mpr ((congrArg (weight w) b).trans ey)
  have opt (C) (hc : C ∈ family X l g) (e : LP.Walk.hits v (r s) C) :
      c (point l g A) ≤ c (point l g C) := by
    rw [show point l g A = x from a]
    exact best _ (mem_family.mp hc) ((target l g w C s).mp e)
  have diff (i) : |r s i - r t i| ≤ (d : ℤ) * D := by
    rw [show r s i - r t i = s i - t i by unfold r; ring]
    exact gap i
  obtain ⟨Z,hz,ez,low,near⟩ := LP.dictionarySensitivity (m.lift l g) D d (w := v)
    (fun e f => diam (g e) (g f)) ha (r s) (r t) ea opt ⟨B,hb,eb⟩ diff
  refine ⟨point l g Z,mem_family.mp hz,(target l g w Z t).mp ez,?_,?_⟩
  · change dist x (point l g Z) ≤ _
    rw [Nat.cast_add]
    refine (congrArg (fun z => dist z (point l g Z)) a.symm).trans_le ?_
    refine (contraction l g A Z).trans ?_
    rw [LP.Walk.formula]
    exact near.trans (add_le_add (Nat.cast_le.mpr (radius_lift X l g w D 0))
      (Nat.cast_le.mpr (radius_lift X l g w D d)))
  exact (low B hb eb).trans_eq (congrArg c b)

end EF.Grid
end
