module
public import FC8Bound
public import FC8Mean

@[expose] public section
noncomputable section
namespace X09
open EF Finset
universe u v
variable {ι : Type u} [Fintype ι] {δ : Type v}
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ}
variable {w : ι → δ → ℤ} {b : δ → ℝ} {x : ι → ℝ}

/-- The minimizers of the lower convex extension on the real slice
are exactly the means of minimum-cost laws on that slice. -/
theorem grid_face_iff [Fintype ↥X] :
    x ∈ gridFace X c w b ↔ ∃ a, Grid.Law X c w b x a ∧
      ∀ y d, Grid.Law X c w b y d → a ≤ d := by
  constructor
  · rintro ⟨hx,low⟩
    have attained := (grid_envelope_min X c hx.1).1
    refine ⟨gridEnvelope X c x,(grid_law_iff X c w b x _).mpr ⟨hx,attained⟩,?_⟩
    intro y d hd
    obtain ⟨hy,mem⟩ := (grid_law_iff X c w b y d).mp hd
    exact (low y hy).trans ((grid_envelope_min X c hy.1).2 mem)
  · rintro ⟨a,hx,low⟩
    obtain ⟨h,mem⟩ := (grid_law_iff X c w b x a).mp hx
    refine ⟨h,?_⟩
    intro y hy
    have ly := (grid_law_iff X c w b y _).mpr ⟨hy,(grid_envelope_min X c hy.1).1⟩
    exact ((grid_envelope_min X c h.1).2 mem).trans (low y _ ly)

/-- Extremality is imposed only on the mean, after minimizing. -/
theorem grid_vertex [Fintype ↥X] (hx : x ∈ (gridFace X c w b).extremePoints ℝ) :
    Grid.Vertex X c w b x := by
  obtain ⟨a,law,low⟩ := grid_face_iff.mp hx.1
  refine ⟨a,law,low,?_⟩
  intro y z hy hz mid
  have fy : y ∈ gridFace X c w b := grid_face_iff.mpr ⟨a,hy,low⟩
  have fz : z ∈ gridFace X c w b := grid_face_iff.mpr ⟨a,hz,low⟩
  have seg : x ∈ openSegment ℝ y z := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mid i]
  exact congrFun (hx.2 fy fz seg)

variable [DecidableEq ι] [Fintype δ]

/-- Corollary 8, first assertion. The finite domain may have negative
coordinates. The prescribed extreme point is in mean space. -/
theorem grid_proximity [Fintype ↥X] (m : Grid.MConvex X c)
    (w : ι → δ → ℤ) (b : δ → ℝ) (s : δ → ℤ) (Δ : ℕ) (hΔ : 0 < Δ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (reach : ∃ y ∈ X, Grid.weight w y = s)
    (x : ι → ℝ) (hx : x ∈ (gridFace X c w b).extremePoints ℝ) :
    ∃ z ∈ X, Grid.weight w z = s ∧ (∀ y ∈ X, Grid.weight w y = s → c z ≤ c y) ∧
      (∑ i, |x i - (z i : ℝ)|) ≤
        (↑(P (Fintype.card δ) Δ + 2 * L (Fintype.card δ) Δ * D b s Δ) : ℝ) := by
  have gap (a) : |b a - (s a : ℝ)| ≤ (D b s Δ : ℝ) * ((2 * Δ : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ceil_gap b s Δ hΔ a
  obtain ⟨z,hz,ez,best,near⟩ := m.proximity (grid_vertex hx)
    (2 * Δ) (D b s Δ) (grid_diam w Δ bd) reach gap
  exact ⟨z,hz,ez,best,near.trans (Nat.cast_le.mpr (grid_radius X w Δ _ bd))⟩

/-- Corollary 8, second assertion. The first integer minimizer is
arbitrary and fixed in advance. This part does not need finiteness of X. -/
theorem grid_sensitivity (m : Grid.MConvex X c)
    (w : ι → δ → ℤ) (s t : δ → ℤ) (Δ : ℕ) (hΔ : 0 < Δ)
    (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (reach : ∃ y ∈ X, Grid.weight w y = t)
    (x : ι → ℤ) (hx : x ∈ X) (ex : Grid.weight w x = s)
    (best : ∀ y ∈ X, Grid.weight w y = s → c x ≤ c y) :
    ∃ z ∈ X, Grid.weight w z = t ∧ (∀ y ∈ X, Grid.weight w y = t → c z ≤ c y) ∧
      (∑ i, |(x i : ℝ) - (z i : ℝ)|) ≤
        (↑(2 * P (Fintype.card δ) Δ + 2 * L (Fintype.card δ) Δ *
          D (fun i => (s i : ℝ)) t Δ) : ℝ) := by
  let b := fun i => (s i : ℝ)
  have gap (a : δ) : |s a - t a| ≤ (D b t Δ : ℤ) * ((2 * Δ : ℕ) : ℤ) := by
    have h : |(s a : ℝ) - (t a : ℝ)| ≤ (D b t Δ : ℝ) * (2 * (Δ : ℝ)) :=
      ceil_gap b t Δ hΔ a
    exact_mod_cast h
  obtain ⟨z,hz,ez,low,near⟩ := m.sensitivity (2 * Δ) (D b t Δ)
    (grid_diam w Δ bd) hx ex best reach gap
  have radii := Nat.add_le_add (grid_radius X w Δ 0 bd) (grid_radius X w Δ (D b t Δ) bd)
  rw [mul_zero, add_zero, ← add_assoc, ← two_mul] at radii
  rw [← Nat.cast_add] at near
  exact ⟨z,hz,ez,low,near.trans (Nat.cast_le.mpr radii)⟩

end X09
end
