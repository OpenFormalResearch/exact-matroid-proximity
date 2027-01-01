module
public import EF.SharpLPMean

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace EF.LP
universe u v w
variable {α : Type u} [DecidableEq α] {δ : Type v}
variable {ι : Type w} [Fintype ι] {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {p : ↥𝓑 → ℝ} {w : α → δ → ℤ} {b : δ → ℝ}

/-- A direct partition into the labels of a given dictionary. -/
theorem dictionary (u : ι → δ → ℤ) (g : α → ι) (hw : ∀ e, w e = u (g e)) (S : Finset α) :
    ∃ X : ι → Finset α, Parts S X ∧ ∀ i, ∀ e ∈ X i, w e = u i := by
  let X := fun i => S.filter (fun e => g e = i)
  refine ⟨X,⟨?_,?_⟩,?_⟩
  · ext e
    simp [X]
  · intro i j ij
    exact disjoint_left.mpr fun _ hi hj =>
      ij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · intro i e he
    rw [hw e,(mem_filter.mp he).2]

/-- m hard coordinates, T distinct labels, coordinate diameter D and target
change at most d times D. Subtraction is truncated in the zero-distance case. -/
def sharpRadius (m T D d : ℕ) : ℕ :=
  let k := (m+1)/2+d
  m + 2 * ((2*m*D+1)^m * (T*(T-1)+k-1) - k)

variable [Fintype α] [Fintype δ]

theorem sharpProximity (val : Valued 𝓑 c) (h : Vertex c w b p)
    (u : ι → δ → ℤ) (g : α → ι) (hw : ∀ e, w e = u (g e))
    (D d : ℕ) (bd : ∀ i j a, |u i a - u j a| ≤ (D : ℤ)) (s : δ → ℤ)
    (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, w e a) = s a)
    (gap : ∀ a, |b a - s a| ≤ (d : ℝ) * D) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, w e a) = s a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c B ≤ c C) ∧
      (∑ e, |marginal p e - inc B e|) ≤
        (sharpRadius (Fintype.card δ) (Fintype.card ι) D d : ℝ) := by
  have diam (e f a) : |w e a - w f a| ≤ (D : ℤ) := by
    rw [hw,hw]
    exact bd _ _ _
  obtain ⟨A,ha,dist,err⟩ := h.sharpReference val D diam
  obtain ⟨t,dual⟩ := h.1.dual
  let fee := fun C => c C + ∑ e ∈ C, toll w t e
  have low (C) (hc : C ∈ 𝓑) : fee A.val ≤ fee C := by
    unfold fee
    rw [toll_eq,toll_eq]
    exact dual A ha ⟨C,hc⟩
  obtain ⟨B,hb,hit,best,near⟩ := closest fee A.val w s reach
  let m := Fintype.card δ
  let k := (m+1)/2+d
  have diff (a) : |(∑ e ∈ A.val, w e a) - (∑ e ∈ B, w e a)| ≤ (k : ℤ) * D := by
    rw [hit]
    have bound : |wt w A.val a - (s a : ℝ)| ≤ (k : ℝ) * D := by
      refine (abs_sub_le _ (b a) _).trans ?_
      unfold k m
      rw [Nat.cast_add,add_mul]
      exact add_le_add (err a) (gap a)
    rw [weight_eq] at bound
    exact_mod_cast bound
  obtain ⟨X,px,wx⟩ := dictionary u g hw (A.val \ B)
  obtain ⟨Y,py,wy⟩ := dictionary u g hw (B \ A.val)
  have close := sharpDistance (val.price (toll w t)) A.property hb low px py wx wy
    D k bd diff near
  refine ⟨B,hb,hit,?_,?_⟩
  · intro C hc hit'
    have cmp := best C hc hit'
    unfold fee at cmp
    rw [same_toll t hit hit'] at cmp
    exact le_of_add_le_add_right cmp
  refine (dist_bound (marginal p) A.val B (val.card_eq A.property hb)).trans ?_
  unfold sharpRadius
  dsimp only
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add dist (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr close) (by norm_num))

end EF.LP
end
