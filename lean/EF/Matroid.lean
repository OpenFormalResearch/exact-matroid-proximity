module
public import EF.Network
public import Mathlib.Combinatorics.Matroid.Circuit

@[expose] public section

open Finset
namespace EF
universe u v
variable {α : Type u} [DecidableEq α] {M : Matroid α}

/-- Symmetric exchange in a Mathlib matroid, obtained from the fact that a
circuit and a cocircuit cannot have a singleton intersection. -/
theorem symmetric_exchange {C D : Finset α} (hc : M.IsBase ↑C) (hd : M.IsBase ↑D)
    {x : α} (hx : x ∈ C \ D) :
    ∃ y ∈ D \ C, M.IsBase ↑(insert y (C.erase x)) ∧ M.IsBase ↑(insert x (D.erase y)) := by
  obtain ⟨hxc,hxd⟩ := mem_sdiff.mp hx
  have hxe : x ∈ M.E := hc.subset_ground hxc
  have hcl : x ∈ M.closure D := by rwa [hd.closure_eq]
  have circ := hd.indep.fundCircuit_isCircuit hcl hxd
  have cocirc := Matroid.fundCocircuit_isCocircuit hxc hc
  have ex : ∃ y ∈ M.fundCircuit x D ∩ M.fundCocircuit x C, y ≠ x := by
    by_contra h
    apply circ.inter_isCocircuit_ne_singleton (e := x) cocirc
    ext y
    rw [Set.mem_singleton_iff]
    exact ⟨fun hy => by_contra fun ne => h ⟨y,hy,ne⟩, by
      rintro rfl
      exact ⟨M.mem_fundCircuit _ _,M.mem_fundCocircuit _ _⟩⟩
  obtain ⟨y,⟨h1,h2⟩,ne⟩ := ex
  have hy : y ∈ D := (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert x D h1)).resolve_left ne
  have hy' := (Set.mem_insert_iff.mp (M.fundCocircuit_subset_insert_compl x C h2)).resolve_left ne
  have hyc : y ∈ M.closure C := by rw [hc.closure_eq]; exact hy'.1
  have ind₁ := (hc.indep.mem_fundCircuit_iff hyc hy'.2).mp
    (hc.mem_fundCocircuit_iff_mem_fundCircuit.mp h2)
  have ind₂ := (hd.indep.mem_fundCircuit_iff hcl hxd).mp h1
  refine ⟨y,mem_sdiff.mpr ⟨hy,hy'.2⟩,?_,?_⟩
  · rw [coe_insert, coe_erase]
    apply hc.exchange_isBase_of_indep hy'.2
    convert ind₁ using 1
    ext z
    by_cases h : z = y <;> simp [h,ne]
  · rw [coe_insert, coe_erase]
    apply hd.exchange_isBase_of_indep hxd
    convert ind₂ using 1
    ext z
    by_cases h : z = x <;> simp [h,ne.symm]

/-- The actual finite family of Mathlib bases. -/
noncomputable def bases [Finite α] (M : Matroid α) : Finset (Finset α) := by
  classical
  letI := Fintype.ofFinite α
  exact univ.filter (fun C : Finset α => M.IsBase ↑C)

omit [DecidableEq α] in
@[simp] theorem mem_bases [Finite α] {C : Finset α} :
    C ∈ bases M ↔ M.IsBase ↑C := by
  classical
  simp [bases]

variable {Γ : Type v} [AddCommGroup Γ]

/-- A modular shift leaves the two sides of the exchange inequality shifted
by exactly the same amount. -/
theorem exchange_weight (w : α → Γ) {C D : Finset α} {x y : α}
    (hx : x ∈ C \ D) (hy : y ∈ D \ C) :
    (∑ e ∈ insert y (C.erase x), w e) + (∑ e ∈ insert x (D.erase y), w e) =
    (∑ e ∈ C, w e) + ∑ e ∈ D, w e := by
  obtain ⟨hxc,hxd⟩ := mem_sdiff.mp hx
  obtain ⟨hyd,hyc⟩ := mem_sdiff.mp hy
  rw [sum_insert (fun h => hyc (mem_erase.mp h).2),
    sum_insert (fun h => hxd (mem_erase.mp h).2),
    ← sum_erase_add C w hxc, ← sum_erase_add D w hyd]
  ac_rfl

variable [LinearOrder Γ]

theorem modular_valued [Finite α] (M : Matroid α) (w : α → Γ) :
    Valued (bases M) (fun C => ∑ e ∈ C, w e) := by
  intro C hc D hd x hx
  obtain ⟨y,hy,hc',hd'⟩ := symmetric_exchange (mem_bases.mp hc) (mem_bases.mp hd) hx
  exact ⟨y,hy,mem_bases.mpr hc',mem_bases.mpr hd',(exchange_weight w hx hy).le⟩

/-- Arbitrary modular pricing preserves valuated exchange. -/
theorem Valued.price [IsOrderedAddMonoid Γ] {𝓑 : Finset (Finset α)} {cost : Finset α → Γ}
    (val : Valued 𝓑 cost) (w : α → Γ) : Valued 𝓑 (fun C => cost C + ∑ e ∈ C, w e) := by
  intro C hc D hd x hx
  obtain ⟨y,hy,hc',hd',p⟩ := val C hc D hd x hx
  refine ⟨y,hy,hc',hd',?_⟩
  dsimp
  rw [add_add_add_comm, exchange_weight w hx hy, add_add_add_comm (cost C)]
  exact add_le_add_left p _

end EF
