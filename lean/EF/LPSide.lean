module
public import EF.LPSensitivity

/-!
# Starting from a prescribed integer optimum

A positive price on elements outside the prescribed basis selects it
uniquely at the integral target. Uniformly small prices give arbitrarily
good feasible distributions in the closed proximity ball. Minimizing the
original expected cost on this compact set removes the perturbation.
-/

@[expose] public section
noncomputable section
namespace EF.LP
open Finset EF.Measure
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α] {δ : Type v} [Fintype δ]
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {w : α → δ → ℤ} {A : Finset α} {s : δ → ℤ}

namespace Side

/-- The total charge is uniformly bounded by ε. Only comparisons with
the distinguished original minimizer need to be strict. -/
theorem perturb (v : Valued 𝓑 c) (ha : A ∈ 𝓑) {ε : ℝ} (pos : 0 < ε) :
    ∃ c' : Finset α → ℝ, Valued 𝓑 c' ∧
      (∀ B, c B ≤ c' B ∧ c' B ≤ c B + ε) ∧
      (∀ B ∈ 𝓑, c A ≤ c B → c' B ≤ c' A → B = A) := by
  let n := (Fintype.card α : ℝ)
  have hn : 0 < n + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  let r := ε / (n + 1)
  have hr : 0 < r := div_pos pos hn
  have scale : r * (n + 1) = ε := div_mul_cancel₀ _ hn.ne'
  let price (e : α) := if e ∈ A then (0 : ℝ) else r
  have nn (e : α) : 0 ≤ price e := by
    unfold price
    split
    · exact le_rfl
    · exact hr.le
  refine ⟨_,v.price price,?_,?_⟩
  · intro B
    refine ⟨le_add_of_nonneg_right (sum_nonneg fun e _ => nn e),add_le_add_right ?_ _⟩
    calc
      _ ≤ ∑ _ ∈ B, r := by
        refine sum_le_sum fun e _ => ?_
        unfold price
        split
        · exact hr.le
        · exact le_rfl
      _ = (B.card : ℝ) * r := by rw [sum_const,nsmul_eq_mul]
      _ ≤ n * r := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr B.card_le_univ) hr.le
      _ ≤ ε := by linarith only [scale,hr]
  · intro B hb low comp
    have free : ∑ e ∈ A, price e = 0 := sum_eq_zero fun _ h => ite_eq_left h
    by_contra bad
    have out : ¬ B ⊆ A := fun sub => bad (eq_of_subset_of_card_le sub (v.card_eq ha hb).le)
    obtain ⟨e,he⟩ := sdiff_nonempty.mpr out
    obtain ⟨eb,ea⟩ := mem_sdiff.mp he
    have fee : 0 < price e := by simpa only [price,ite_eq_right ea] using hr
    have pay : 0 < ∑ e ∈ B, price e := sum_pos' (fun j _ => nn j) ⟨e,eb,fee⟩
    linarith only [low,comp,free,pay]

theorem compare {τ : Type u} [Fintype τ] {p g g' : τ → ℝ} {ε : ℝ}
    (h : ∀ t, g t ≤ g' t ∧ g' t ≤ g t + ε) (hp : Prob p) :
    avg p g ≤ avg p g' ∧ avg p g' ≤ avg p g + ε := by
  constructor
  · exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t).1 (hp.1 t)
  · calc
      _ ≤ avg p (fun t => g t + ε) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t).2 (hp.1 t)
      _ = avg p g + avg p (fun _ => ε) := by simp only [avg,mul_add,sum_add_distrib]
      _ = _ := by rw [avg_const p hp.2]

theorem approximate (v : Valued 𝓑 c) (ha : A ∈ 𝓑)
    (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (eq : ∀ a, (∑ e ∈ A, w e a) = s a)
    (best : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c A ≤ c C)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ p, Feas (col 𝓑 w) (fun a => (s a : ℝ)) p ∧
      (∑ e, |marginal p e - inc A e|) ≤ (radius (Fintype.card δ) Δ 0 : ℝ) ∧
      ∀ y, Feas (col 𝓑 w) (fun a => (s a : ℝ)) y →
        avg p (obj 𝓑 c) ≤ avg y (obj 𝓑 c) + ε := by
  obtain ⟨c',v',close,strict⟩ := perturb v ha pos
  obtain ⟨q,hq⟩ := atom_feasible ha eq
  obtain ⟨p,hp⟩ := exists_vertex hq c'
  obtain ⟨B,hb,hit,low,d⟩ := proximity v' hp Δ 0 bd s ⟨A,ha,eq⟩ (fun _ => by simp)
  have same : B = A := strict B hb (best B hb hit) (low A ha eq)
  subst B
  refine ⟨p,hp.1.1,d,fun y hy => ?_⟩
  have control (C : ↥𝓑) : obj 𝓑 c C ≤ obj 𝓑 c' C ∧ obj 𝓑 c' C ≤ obj 𝓑 c C + ε :=
    close C.val
  exact (compare control hp.1.1.1).1.trans
    ((hp.1.2 y hy).trans (compare control hy.1).2)

theorem closed_ball (A : Finset α) (R : ℝ) :
    IsClosed {q : ↥𝓑 → ℝ | (∑ e, |marginal q e - inc A e|) ≤ R} := by
  apply isClosed_le _ continuous_const
  unfold marginal
  exact continuous_finsetSum _ fun _ _ => ((avg_continuous _).sub continuous_const).abs

end Side

/-- Every prescribed optimal integral basis has an original LP optimum
within the zero-gap radius. Extremality of this optimum is not assumed. -/
theorem close_side (v : Valued 𝓑 c) (ha : A ∈ 𝓑)
    (Δ : ℕ) (bd : ∀ e a, |w e a| ≤ (Δ : ℤ))
    (eq : ∀ a, (∑ e ∈ A, w e a) = s a)
    (best : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, w e a) = s a) → c A ≤ c C) :
    ∃ q, Optimal (col 𝓑 w) (obj 𝓑 c) (fun a => (s a : ℝ)) q ∧
      (∑ e, |marginal q e - inc A e|) ≤ (radius (Fintype.card δ) Δ 0 : ℝ) := by
  let R := (radius (Fintype.card δ) Δ 0 : ℝ)
  let T := {q | Feas (col 𝓑 w) (fun a => (s a : ℝ)) q} ∩
    {q | (∑ e, |marginal q e - inc A e|) ≤ R}
  have compact : IsCompact T :=
    (Existence.compact_feas (col 𝓑 w) (fun a => (s a : ℝ))).inter_right
      (Side.closed_ball A R)
  obtain ⟨x,hx,dx,_⟩ := Side.approximate v ha Δ bd eq best zero_lt_one
  obtain ⟨q,hq,minimum⟩ := compact.exists_isMinOn ⟨x,hx,dx⟩
    (avg_continuous (obj 𝓑 c)).continuousOn
  refine ⟨q,⟨hq.1,?_⟩,hq.2⟩
  intro y hy
  by_contra bad
  have gap : 0 < avg q (obj 𝓑 c) - avg y (obj 𝓑 c) := sub_pos.mpr (lt_of_not_ge bad)
  obtain ⟨p,hp,dp,ap⟩ := Side.approximate v ha Δ bd eq best (half_pos gap)
  have lo : avg q (obj 𝓑 c) ≤ avg p (obj 𝓑 c) := minimum (show p ∈ T from ⟨hp,dp⟩)
  linarith only [lo,gap,ap y hy]

end EF.LP
end
