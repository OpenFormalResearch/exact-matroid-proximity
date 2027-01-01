module
public import EF.WalkMetric

@[expose] public section
noncomputable section
namespace EF.LP.Walk
open Finset
universe u v
variable {α : Type u} [DecidableEq α] [Fintype α] {δ : Type v}
variable {𝓑 : Finset (Finset α)} {c : Finset α → ℝ}
variable {w : α → δ → ℤ} {s : δ → ℤ} {A B Z : Finset α}

def hits (w : α → δ → ℤ) (s : δ → ℤ) (A : Finset α) : Prop :=
  ∀ a, (∑ e ∈ A, w e a) = s a

def slope (c : Finset α → ℝ) (A B : Finset α) := (c B - c A) / len A B

omit [Fintype α] in
theorem slope_eq (c : Finset α → ℝ) (ab : A ≠ B) :
    slope c A B * len A B = c B - c A :=
  div_mul_cancel₀ _ (positive ab).ne'

theorem tilt (val : Valued 𝓑 c) (A : Finset α) (a : ℝ) :
    Valued 𝓑 (fun C => c C + a * len A C) := by
  let t (e : α) := a * (1 - 2 * inc A e)
  have eq (C : Finset α) :
      c C + a * len A C = c C + ∑ e ∈ C, t e + a * (A.card : ℝ) := by
    rw [linear,mul_add,mul_sum]
    unfold t
    ring
  intro C hc D hd e he
  obtain ⟨f,hf,h₁,h₂,low⟩ := (val.price t) _ hc _ hd _ he
  refine ⟨f,hf,h₁,h₂,?_⟩
  simp only [eq]
  linarith only [low]

/-- Penalize all points outside the Boolean interval. The penalty is
modular up to a constant, so the original family and its rank survive. -/
theorem isolate (val : Valued 𝓑 c) (ha : A ∈ 𝓑) (tie : c A = c Z)
    (safe : ∀ C ∈ 𝓑, hits w s C → Between A C Z → C ≠ A → C ≠ Z → c A < c C) :
    ∃ g : Finset α → ℝ, Valued 𝓑 g ∧ g A = g Z ∧
      ∀ C ∈ 𝓑, hits w s C → C ≠ A → C ≠ Z → g A < g C := by
  let gap C := len A C + len C Z - len A Z
  let quote C := (c A - c C) / gap C
  obtain ⟨U,_,maxq⟩ := exists_max_image 𝓑 quote ⟨A,ha⟩
  let t := quote U + 1
  let g C := c C + t * len A C + t * len Z C
  have cost (C) : g C = c C + t * len A Z + t * gap C := by
    unfold g gap
    rw [length_symm Z C]
    ring
  have zero : gap A = 0 := by simp [gap,self]
  refine ⟨g,tilt (tilt val A t) Z t,?_,?_⟩
  · simp [cost,zero,tie,show gap Z = 0 by simp [gap,self]]
  intro C hc eq na nz
  rw [cost,cost,zero,mul_zero,add_zero]
  by_cases h : Between A C Z
  · have z : gap C = 0 := sub_eq_zero.mpr h
    rw [z,mul_zero,add_zero]
    exact add_lt_add_left (safe C hc eq h na nz) _
  have p : 0 < gap C := sub_pos.mpr (lt_of_le_of_ne (tri A C Z) (Ne.symm h))
  have lt : quote C < t := (maxq C hc).trans_lt (lt_add_one _)
  have strict : c A - c C < t * gap C := (div_lt_iff₀ p).mp lt
  linarith only [strict]

variable [Fintype δ]

def bound (𝓑 : Finset (Finset α)) (w : α → δ → ℤ) (D : ℕ) : ℝ :=
  2 * (dictionaryRadius 𝓑 w D 0 : ℝ) + 2 * ((effectiveRank 𝓑 w : ℝ) + 1)

/-- Strictly higher slopes at all interior feasible points force a short
chord, even when neither endpoint is optimal in the whole fibre. -/
theorem short (val : Valued 𝓑 c) (D : ℕ)
    (diam : ∀ e f a, |w e a - w f a| ≤ (D : ℤ))
    (ha : A ∈ 𝓑) (hz : Z ∈ 𝓑) (ea : hits w s A) (ez : hits w s Z) (az : A ≠ Z)
    (safe : ∀ C ∈ 𝓑, hits w s C → Between A C Z → A ≠ C → C ≠ Z →
      slope c A Z < slope c A C) :
    len A Z ≤ bound 𝓑 w D := by
  let t := slope c A Z
  let f C := c C + (-t) * len A C
  have tie : f A = f Z := by
    unfold f t
    rw [self,neg_mul,neg_mul]
    linarith only [slope_eq c az]
  have inner (C) (hc : C ∈ 𝓑) (ec : hits w s C) (h : Between A C Z)
      (na : C ≠ A) (nz : C ≠ Z) : f A < f C := by
    have lt := (lt_div_iff₀ (positive na.symm)).mp (safe C hc ec h na.symm nz)
    unfold f t
    rw [self,neg_mul,neg_mul]
    linarith only [lt]
  obtain ⟨g,vg,e,all⟩ := isolate (tilt val A (-t)) ha tie inner
  have ba (C) (hc : C ∈ 𝓑) (ec : hits w s C) : g A ≤ g C := by
    by_cases na : C = A
    · exact na.symm ▸ le_rfl
    by_cases nz : C = Z
    · exact (e.trans (congrArg g nz.symm)).le
    exact (all C hc ec na nz).le
  rw [formula]
  refine dictionaryEdge vg ha hz D diam ea ez ba (fun C hc ec => e.symm.trans_le (ba C hc ec)) ?_
  intro C hc ec opt
  by_contra! n
  exact (all C hc ec n.1 n.2).not_ge (opt A ha ea)

end EF.LP.Walk
end
