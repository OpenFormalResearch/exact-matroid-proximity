module
public import X09Polytope
public import EF.LPEdge

/-!
An extreme segment in a finite hull can be exposed on the generators.
This argument uses only the finite Farkas lemma already used for pricing.
-/

@[expose] public section
noncomputable section
namespace FC7
open Finset EF EF.LP EF.Measure

universe u v
variable {α : Type u} {ι : Type v}

/-- A segment endpoint is extreme, including for a singleton segment. -/
theorem endpoint (x y : α → ℝ) : x ∈ (segment ℝ x y).extremePoints ℝ := by
  refine ⟨left_mem_segment ℝ _ _, ?_⟩
  intro u hu v hv h
  rw [segment_eq_image'] at hu hv
  obtain ⟨a,⟨ha,_⟩,rfl⟩ := hu
  obtain ⟨b,⟨hb,_⟩,rfl⟩ := hv
  obtain ⟨r,s,hr,hs,hrs,e⟩ := h
  rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,
    ← add_smul,hrs,one_smul,add_eq_left] at e
  rcases smul_eq_zero.mp e with h|h
  · have az : a = 0 := by
      rcases ha.eq_or_lt with z|p
      · exact z.symm
      exact ((add_pos_of_pos_of_nonneg (mul_pos hr p) (mul_nonneg hs.le hb)).ne h.symm).elim
    simp only [az,zero_smul,add_zero]
  · simp only [h,smul_zero,add_zero]

/-- If a barycentre belongs to an extreme subset, its support does too.
No positivity assumption on the mass left after deleting the atom is needed. -/
theorem support_in_face [Fintype ι] {S : Set (α → ℝ)} {z : ι → α → ℝ}
    {G : Set (α → ℝ)} (h : IsExtreme ℝ (convexHull ℝ S) G)
    (hz : ∀ i, z i ∈ S) {r : ι → ℝ} (nn : ∀ i, 0 ≤ r i)
    (hm : univ.centerMass r z ∈ G) {i : ι} (hi : 0 < r i) : z i ∈ G := by
  classical
  let t := univ.erase i
  have rest : 0 ≤ ∑ j ∈ t, r j := sum_nonneg fun j _ => nn j
  rcases rest.eq_or_lt with zero|pos
  · have van := (sum_eq_zero_iff_of_nonneg (s := t) (f := r)
        (fun j _ => nn j)).mp zero.symm
    have drop : ({i} : Finset ι).centerMass r z = univ.centerMass r z :=
      centerMass_subset z (subset_univ _) fun j hj out =>
        van j (mem_erase.mpr ⟨fun e => out (mem_singleton.mpr e), hj⟩)
    rwa [← drop,centerMass_singleton i z hi.ne'] at hm
  · have total := add_pos hi pos
    have hx := subset_convexHull ℝ S (hz i)
    have hy := t.centerMass_mem_convexHull (z := z) (fun j _ => nn j) pos (fun j _ => hz j)
    have ins : insert i t = univ := insert_erase (mem_univ i)
    rw [← ins, centerMass_insert i t z (notMem_erase _ _) pos.ne'] at hm
    exact h.left_mem_of_mem_openSegment hx hy hm
      ⟨_,_,div_pos hi total,div_pos pos total,by rw [← add_div,div_self total.ne'],rfl⟩

variable [Fintype α] [Fintype ι]

/-- A price attaining its minimum at both endpoints, and strictly larger
on every generator outside the segment. -/
theorem expose {S : Set (α → ℝ)} {x y : α → ℝ} (z : ι → α → ℝ)
    (hz : ∀ i, z i ∈ S) (hx : ∃ i, z i = x) (hy : ∃ i, z i = y)
    (h : IsExtreme ℝ (convexHull ℝ S) (segment ℝ x y)) :
    ∃ t : α → ℝ, (∑ e, t e * x e) = (∑ e, t e * y e) ∧
      ∀ i, z i ∉ segment ℝ x y → (∑ e, t e * x e) < (∑ e, t e * z i e) := by
  classical
  let m := fun e => (x e + y e) / 2
  let g := fun i => if z i ∈ segment ℝ x y then (0 : ℝ) else -1
  let v := fun e i => z i e - m e
  have hm : m ∈ segment ℝ x y := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext e
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,m]
    ring
  have test (r : ι → ℝ) (nn : ∀ i, 0 ≤ r i) (bal : ∀ e, avg r (v e) = 0) :
      0 ≤ avg r g := by
    refine sum_nonneg fun i _ => ?_
    rcases (nn i).eq_or_lt with zero|pos
    · rw [← zero,zero_mul]
    have tot : 0 < ∑ j, r j := pos.trans_le (single_le_sum (fun j _ => nn j) (mem_univ i))
    have eq : univ.centerMass r z = m := by
      funext e
      have d := bal e
      rw [show v e = (fun j => z j e - m e) from rfl,
        Dual.centered r (fun j => z j e),sub_eq_zero] at d
      simp only [centerMass,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
      rw [← show (∑ j, r j) * m e = ∑ j, r j * z j e from d.symm,
        inv_mul_cancel_left₀ tot.ne']
    have point := support_in_face h hz nn (eq.symm ▸ hm) pos
    simp only [g,ite_eq_left point,mul_zero,le_refl]
  obtain ⟨t,low⟩ := Dual.farkas g v test
  have bound (i : ι) : (∑ e, t e * m e) ≤ g i + (∑ e, t e * z i e) := by
    have hi := low i
    simp only [v,mul_sub,sum_sub_distrib] at hi
    linarith only [hi]
  have avgEq : 2 * (∑ e, t e * m e) = (∑ e, t e * x e) + (∑ e, t e * y e) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by unfold m; ring
  obtain ⟨i,ei⟩ := hx
  obtain ⟨j,ej⟩ := hy
  have bi := bound i
  have bj := bound j
  simp only [g,ei,ej,ite_eq_left (left_mem_segment ℝ x y),ite_eq_left (right_mem_segment ℝ x y),
    zero_add] at bi bj
  refine ⟨t, by linarith only [avgEq,bi,bj], ?_⟩
  intro k out
  have bk := bound k
  rw [show g k = -1 from ite_eq_right out] at bk
  linarith only [avgEq,bi,bj,bk]

end FC7
end
