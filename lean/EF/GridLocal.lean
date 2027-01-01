module
public import EF.GridPath

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset
universe u v
variable {ι : Type u} [Fintype ι] {δ : Type v}
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ} {s : δ → ℤ}
variable {x y : ι → ℤ}

/-- Optimality on the exact integer fibre. -/
def Best (X : Set (ι → ℤ)) (c : (ι → ℤ) → ℝ) (w : ι → δ → ℤ) (s x) :=
  ∀ z ∈ X, weight w z = s → c x ≤ c z

theorem dist_pos (ne : x ≠ y) : 0 < dist x y := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have diff : (x i : ℝ) ≠ y i := by exact_mod_cast h
  exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr (sub_ne_zero.mpr diff)⟩

variable [DecidableEq ι] [Fintype δ]

theorem MConvex.descent (m : MConvex X c) (D : ℕ)
    (diam : ∀ i j a, |w i a - w j a| ≤ (D : ℤ))
    (hx : x ∈ X) (hy : y ∈ X) (ex : weight w x = s) (ey : weight w y = s)
    (cheap : c y < c x) :
    ∃ z ∈ X, weight w z = s ∧ (∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) ∧
      2 ≤ dist x z ∧ dist x z ≤ bound X w D ∧ c z < c x ∧ rate c x z ≤ rate c x y := by
  obtain ⟨n,p,t⟩ := m.path D diam hx hy ex ey
  have ne : x ≠ y := fun eq => cheap.ne (congrArg c eq.symm)
  have one : 0 < n := by
    by_contra! bad
    exact ne (t.start.symm.trans ((congrArg p (by omega : 0 = n)).trans t.finish))
  obtain ⟨hz,ez⟩ := t.legal 1 one
  have range (i : ι) : min (x i) (y i) ≤ p 1 i ∧ p 1 i ≤ max (x i) (y i) := by
    have a := t.monotone 0 1 (by omega) one i
    have b := t.monotone 1 n one le_rfl i
    rw [t.start] at a
    rw [t.finish] at b
    rcases le_total (x i) (y i) with lo|hi
    · exact ⟨(min_le_left _ _).trans (a.1 lo),(b.1 lo).trans (le_max_right _ _)⟩
    exact ⟨(min_le_right _ _).trans (b.2 hi),(a.2 hi).trans (le_max_left _ _)⟩
  have size := t.small 0 one
  have cmp := t.first 0 n one le_rfl
  rw [t.start] at size cmp
  rw [t.finish] at cmp
  have neg : rate c x y < 0 := div_neg_of_neg_of_pos (sub_neg.mpr cheap) (dist_pos ne)
  have cost := (div_lt_iff₀ (show 0 < dist x (p 1) from lt_of_lt_of_le (by norm_num) size.1)).mp
    (cmp.trans_lt neg)
  rw [zero_mul] at cost
  exact ⟨_,hz,ez,range,size.1,size.2,sub_neg.mp cost,cmp⟩

theorem MConvex.local_iff_global (m : MConvex X c) (D : ℕ)
    (diam : ∀ i j a, |w i a - w j a| ≤ (D : ℤ)) (hx : x ∈ X) (ex : weight w x = s) :
    (∀ y ∈ X, weight w y = s → dist x y ≤ bound X w D → c x ≤ c y) ↔ Best X c w s x := by
  constructor
  · intro localMin y hy ey
    by_contra! cheaper
    obtain ⟨z,hz,ez,_,_,small,low,_⟩ := m.descent D diam hx hy ex ey cheaper
    exact low.not_ge (localMin z hz ez small)
  exact fun h y hy ey _ => h y hy ey

end EF.Grid
end
