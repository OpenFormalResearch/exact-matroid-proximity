module
public import EF.GridLocal

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset
open scoped Classical
universe u v
variable {ι : Type u} [Fintype ι] {δ : Type v}
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ} {s : δ → ℤ}

def err (x : ι → ℝ) (y : ι → ℤ) : ℝ := ∑ i, |x i - (y i : ℝ)|

theorem entry {x : ι → ℝ} {y : ι → ℤ} {R : ℕ} (b : err x y ≤ (R : ℝ)) (i : ι) :
    |x i - (y i : ℝ)| ≤ (R : ℝ) :=
  (single_le_sum (f := fun j => |x j - (y j : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_univ i)).trans b

/-- A fixed real ball contains finitely many lattice points. One integral
point in it supplies the center of an integer box of twice the radius. -/
theorem finite_ball (x : ι → ℝ) (R : ℕ) : {y | err x y ≤ (R : ℝ)}.Finite := by
  let T := {y | err x y ≤ (R : ℝ)}
  rcases T.eq_empty_or_nonempty with e|⟨z,hz⟩
  · rw [show {y | err x y ≤ (R : ℝ)} = ∅ from e]
    exact Set.finite_empty
  let I i := Set.Icc (z i - (2:ℤ)*R) (z i + (2:ℤ)*R)
  have box : {y : ι → ℤ | ∀ i, y i ∈ I i}.Finite := Set.Finite.pi' (fun i => Set.finite_Icc _ _)
  apply box.subset
  intro y hy i
  have a := abs_le.mp (entry (show err x y ≤ (R : ℝ) from hy) i)
  have b := abs_le.mp (entry (show err x z ≤ (R : ℝ) from hz) i)
  have lo : (z i : ℝ) - 2*R ≤ (y i : ℝ) := by linarith only [a,b]
  have hi : (y i : ℝ) ≤ (z i : ℝ) + 2*R := by linarith only [a,b]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

/-- Uniform comparison with each feasible competitor implies existence
of a global minimum, even on an unbounded domain. -/
theorem attain (x : ι → ℝ) (R : ℕ) (reach : ∃ z ∈ X, weight w z = s)
    (near : ∀ z ∈ X, weight w z = s →
      ∃ y ∈ X, weight w y = s ∧ err x y ≤ (R : ℝ) ∧ c y ≤ c z) :
    ∃ y ∈ X, weight w y = s ∧ Best X c w s y ∧ err x y ≤ (R : ℝ) := by
  let S := {y | y ∈ X ∧ weight w y = s ∧ err x y ≤ (R : ℝ)}
  have fin : S.Finite := (finite_ball x R).subset (fun _ h => h.2.2)
  obtain ⟨a,ha,ea⟩ := reach
  obtain ⟨b,hb,eb,db,_⟩ := near a ha ea
  have ne : fin.toFinset.Nonempty := ⟨b,fin.mem_toFinset.mpr ⟨hb,eb,db⟩⟩
  obtain ⟨y,hy,low⟩ := exists_min_image fin.toFinset c ne
  obtain ⟨m,e,d⟩ := fin.mem_toFinset.mp hy
  refine ⟨y,m,e,?_,d⟩
  intro z hz ez
  obtain ⟨q,hq,eq,dq,le⟩ := near z hz ez
  exact (low q (fin.mem_toFinset.mpr ⟨hq,eq,dq⟩)).trans le

end EF.Grid
end
