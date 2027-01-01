module
public import EF.GridAffine

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
open scoped Classical
universe u z
variable {ι : Type u} [Fintype ι] {δ : Type z}
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ}
variable {b : δ → ℝ} {x : ι → ℝ} {s : δ → ℤ}

/-- An attained optimal finite-support mean, with no extremality condition. -/
def OptimalMean (X : Set (ι → ℤ)) (c : (ι → ℤ) → ℝ) (w : ι → δ → ℤ)
    (b : δ → ℝ) (x : ι → ℝ) : Prop :=
  ∃ a, Law X c w b x a ∧ ∀ y d, Law X c w b y d → a ≤ d

theorem triangle (x y : ι → ℝ) (z : ι → ℤ) :
    err x z ≤ (∑ i, |x i - y i|) + err y z := by
  unfold err
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_sub_le _ _ _

variable [DecidableEq ι]

theorem OptimalMean.pinned_lift (h : OptimalMean X c w b x) (m : MConvex X c)
    {y : ι → ℤ} (hy : y ∈ X) :
    ∃ l U, (∃ A ∈ family X l (tag U), point l (tag U) A = y) ∧
      ∃ p : ↥(family X l (tag U)) → ℝ,
        Optimal (col (family X l (tag U)) (w ∘ tag U))
          (obj _ (fun C => c (point l (tag U) C))) (shifted l w b) p ∧
        mean l (tag U) p = x ∧ ∀ e f, varies p e → varies p f → tag U e = tag U f → e = f := by
  obtain ⟨a,law,low⟩ := h
  obtain ⟨l,U,extra,p,hp,e,d⟩ := law.lift hy
  have opt : Optimal (col (family X l (tag U)) (w ∘ tag U))
      (obj _ (fun C => c (point l (tag U) C))) (shifted l w b) p :=
    ⟨hp,fun q hq => d.trans_le (low _ _ (Law.of_slots hq c))⟩
  obtain ⟨q,hq,f,one⟩ := pin m opt
  exact ⟨l,U,extra,q,hq,f.trans e,one⟩

variable [Fintype δ]

theorem MConvex.approx (m : MConvex X c) (h : OptimalMean X c w b x)
    (D d : ℕ) (diam : ∀ i j a, |w i a - w j a| ≤ (D : ℤ))
    {y : ι → ℤ} (hy : y ∈ X) (ey : weight w y = s)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D) :
    ∃ z ∈ X, weight w z = s ∧ c z ≤ c y ∧ ∃ u,
      Box x u ∧ (∑ i, |x i - u i|) ≤ spread x ∧ err u z ≤ (radius X w D d : ℝ) := by
  obtain ⟨l,U,⟨A,ha,a⟩,p,hp,e,one⟩ := h.pinned_lift m hy
  obtain ⟨q,hq,box,near⟩ := boxed_vertex hp one e
  obtain ⟨z,hz,ez,small,cheap⟩ :=
    m.near_slot hq D d diam ha ((congrArg (weight w) a).trans ey) gap
  exact ⟨z,hz,ez,cheap.trans_eq (congrArg c a),_,box,near,small⟩

/-- Simultaneous proximity to the unit box and an additive variance
bound for any optimal finite-support mean, also for unbounded domains. -/
theorem MConvex.any_mean (m : MConvex X c) (h : OptimalMean X c w b x)
    (D d : ℕ) (diam : ∀ i j a, |w i a - w j a| ≤ (D : ℤ))
    (reach : ∃ y ∈ X, weight w y = s)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D) :
    ∃ z ∈ X, weight w z = s ∧ Best X c w s z ∧
      err x z ≤ (radius X w D d : ℝ) + spread x ∧
      ∃ u, Box x u ∧ err u z ≤ (radius X w D d : ℝ) := by
  have exists_cheap (y) (hy : y ∈ X) (ey : weight w y = s) :
      ∃ z ∈ X, weight w z = s ∧ err x z ≤ ((Fintype.card ι + radius X w D d : ℕ) : ℝ) ∧
        c z ≤ c y := by
    obtain ⟨z,hz,ez,cheap,u,box,_,near⟩ := m.approx h D d diam hy ey gap
    rw [Nat.cast_add]
    exact ⟨z,hz,ez,(triangle x u z).trans (add_le_add box.coarse near),cheap⟩
  obtain ⟨y,hy,ey,best,_⟩ := attain x _ reach exists_cheap
  obtain ⟨z,hz,ez,cheap,u,box,near,dist⟩ := m.approx h D d diam hy ey gap
  exact ⟨z,hz,ez,fun a ha ea => cheap.trans (best a ha ea),
    (triangle x u z).trans ((add_le_add near dist).trans_eq (add_comm _ _)),u,box,dist⟩

end EF.Grid
end
