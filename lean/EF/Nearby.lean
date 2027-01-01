module
public import EF.Distance
public import EF.Types

@[expose] public section

open Finset
namespace EF
universe u w
variable {α : Type u} [DecidableEq α] {δ : Type w}
variable {𝓑 : Finset (Finset α)} {cost : Finset α → ℝ} {A B : Finset α}

/-- Pick a target optimum closest to a fixed reference basis. -/
theorem closest (cost : Finset α → ℝ) (A : Finset α) (W : α → δ → ℤ) (t : δ → ℤ)
    (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, W e a) = t a) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, W e a) = t a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, W e a) = t a) → cost B ≤ cost C) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, W e a) = ∑ e ∈ B, W e a) →
        cost C ≤ cost B → (A \ B).card ≤ (A \ C).card) := by
  classical
  let S := 𝓑.filter fun C => ∀ a, (∑ e ∈ C, W e a) = t a
  obtain ⟨R,m,hit⟩ := reach
  have nonempty : S.Nonempty := ⟨R,mem_filter.mpr ⟨m,hit⟩⟩
  obtain ⟨C,hc,low⟩ := exists_min_image S cost nonempty
  let H := S.filter fun T => cost T ≤ cost C
  have some : H.Nonempty := ⟨C,mem_filter.mpr ⟨hc,le_rfl⟩⟩
  obtain ⟨B,hb,near⟩ := exists_min_image H (fun T => (A \ T).card) some
  obtain ⟨hS,cheap⟩ := mem_filter.mp hb
  obtain ⟨mB,hitB⟩ := mem_filter.mp hS
  refine ⟨B,mB,hitB,fun T hT ht => cheap.trans (low T (mem_filter.mpr ⟨hT,ht⟩)),?_⟩
  intro T mT eq price
  exact near T (mem_filter.mpr ⟨mem_filter.mpr ⟨mT,fun a => (eq a).trans (hitB a)⟩,
    price.trans cheap⟩)

variable [Fintype δ]

/-- Absolute weight bounds give an explicit dimension-dependent distance. -/
theorem boundedDistance (val : Valued 𝓑 cost) (ha : A ∈ 𝓑) (hb : B ∈ 𝓑)
    (opt : ∀ C ∈ 𝓑, cost A ≤ cost C) (W : α → δ → ℤ) (Δ d : ℕ)
    (bd : ∀ C ∈ 𝓑, ∀ e ∈ C, ∀ a, |W e a| ≤ (Δ : ℤ))
    (diff : ∀ a, |(∑ e ∈ A, W e a) - (∑ e ∈ B, W e a)| ≤ (d : ℤ) * (2 * (Δ : ℤ)))
    (near : ∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, W e a) = ∑ e ∈ B, W e a) →
      cost C ≤ cost B → (A \ B).card ≤ (A \ C).card) :
    (A \ B).card ≤ (4 * Fintype.card δ * Δ + 1)^Fintype.card δ *
      (((2 * Δ + 1)^Fintype.card δ)^2 + d) := by
  classical
  obtain ⟨X,px,wx⟩ := typeParts (T := A \ B) (W := W) (Δ := Δ)
    (fun e he => bd A ha e (mem_sdiff.mp he).1)
  obtain ⟨Y,py,wy⟩ := typeParts (T := B \ A) (W := W) (Δ := Δ)
    (fun e he => bd B hb e (mem_sdiff.mp he).1)
  have diff' (a) : |(∑ e ∈ A, W e a) - (∑ e ∈ B, W e a)| ≤
      (d : ℤ) * ((2 * Δ : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using diff a
  have dist := typedDistance val ha hb opt px py wx wy (2 * Δ) d decodeBound diff' near
  rw [boxCard,show 2 * Fintype.card δ * (2 * Δ) = 4 * Fintype.card δ * Δ by ring] at dist
  rw [sq]
  exact dist

/-- Given any globally optimal reference basis and any attainable target
weight, some optimum at that target satisfies the explicit one-sided
distance bound. The reference basis and all weights are fixed in advance. -/
theorem nearby (val : Valued 𝓑 cost) (ha : A ∈ 𝓑)
    (opt : ∀ C ∈ 𝓑, cost A ≤ cost C)
    (W : α → δ → ℤ) (Δ d : ℕ)
    (bd : ∀ C ∈ 𝓑, ∀ e ∈ C, ∀ a, |W e a| ≤ (Δ : ℤ))
    (t : δ → ℤ) (reach : ∃ C ∈ 𝓑, ∀ a, (∑ e ∈ C, W e a) = t a)
    (diff : ∀ a, |(∑ e ∈ A, W e a) - t a| ≤ (d : ℤ) * (2 * (Δ : ℤ))) :
    ∃ B ∈ 𝓑, (∀ a, (∑ e ∈ B, W e a) = t a) ∧
      (∀ C ∈ 𝓑, (∀ a, (∑ e ∈ C, W e a) = t a) → cost B ≤ cost C) ∧
      (A \ B).card ≤ (4 * Fintype.card δ * Δ + 1)^Fintype.card δ *
        (((2 * Δ + 1)^Fintype.card δ)^2 + d) := by
  obtain ⟨B,hb,hit,low,near⟩ := closest cost A W t reach
  refine ⟨B,hb,hit,low,boundedDistance val ha hb opt W Δ d bd ?_ near⟩
  intro a
  rw [hit a]
  exact diff a

end EF
