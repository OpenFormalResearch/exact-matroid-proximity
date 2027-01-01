module
public import EF.GridAverage

@[expose] public section
noncomputable section
namespace EF.Grid
open Finset Measure LP
universe u z
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {δ : Type z} [Fintype δ]
variable {X : Set (ι → ℤ)} {c : (ι → ℤ) → ℝ} {w : ι → δ → ℤ}
variable {b : δ → ℝ} {x : ι → ℝ} {s : δ → ℤ}

/-- A joint finite law coupling exact integer minimizers with points in
the unit rounding box. The auxiliary means have barycenter x. Each
sample pair is within the proximity radius, and so are the barycenters.
Only the expected sample distance incurs the extra variance term. -/
theorem MConvex.near_law (m : MConvex X c) (h : OptimalMean X c w b x)
    (D d : ℕ) (diam : ∀ i j a, |w i a - w j a| ≤ (D : ℤ))
    (reach : ∃ y ∈ X, weight w y = s)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D) :
    ∃ (σ : Type u) (_ : Fintype σ) (a : σ → ℝ) (u : σ → ι → ℝ) (z : σ → ι → ℤ),
      Prob a ∧ (∀ j, z j ∈ X ∧ weight w (z j) = s ∧ Best X c w s (z j)) ∧
      (∀ j, Box x (u j) ∧ err (u j) (z j) ≤ (radius X w D d : ℝ)) ∧
      (∀ i, avg a (fun j => u j i) = x i) ∧
      (∑ i, |x i - avg a (fun j => (z j i : ℝ))|) ≤ (radius X w D d : ℝ) ∧
      avg a (fun j => err x (z j)) ≤ (radius X w D d : ℝ) + spread x := by
  obtain ⟨y,hy,ey,best,_,_⟩ := m.any_mean h D d diam reach gap
  obtain ⟨l,U,⟨A,ha,a⟩,p,hp,e,one⟩ := h.pinned_lift m hy
  obtain ⟨σ,inst,r,q,mass,v,fit⟩ := decompose hp one e
  let u (j : σ) := mean l (tag U) (q j)
  have all (j : σ) : ∃ z ∈ X, weight w z = s ∧ Best X c w s z ∧
      err (u j) z ≤ (radius X w D d : ℝ) := by
    obtain ⟨z,hz,ez,small,cheap⟩ :=
      m.near_slot (v j).1 D d diam ha ((congrArg (weight w) a).trans ey) gap
    have low := cheap.trans_eq (congrArg c a)
    exact ⟨z,hz,ez,fun t ht et => low.trans (best _ ht et),small⟩
  choose z mem hit opt near using all
  have same (j) : Box x (u j) := (v j).2
  exact ⟨σ,inst,r,u,z,mass,fun j => ⟨mem j,hit j,opt j⟩,
    fun j => ⟨same j,near j⟩,fit,mean_bound mass fit near,avg_bound mass fit same near⟩

end EF.Grid
end
